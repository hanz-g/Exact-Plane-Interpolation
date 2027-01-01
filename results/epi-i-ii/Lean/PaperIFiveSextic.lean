import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Sqrt

namespace PaperIFiveSextic
abbrev F := ZMod 1021
theorem prime1021 : Nat.Prime 1021 := by
  have b : Nat.sqrt 1021 < 32 := Nat.sqrt_lt.mpr (by decide)
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  intro m hm hl
  exact (show ∀ i : Fin 32, 2 ≤ i.val → ¬i.val ∣ 1021 by decide)
    ⟨m,lt_of_le_of_lt hl b⟩ hm
local instance : Fact (Nat.Prime 1021) := ⟨prime1021⟩
def rho (i : Fin 5) : F := ((#[1,589,676,802,995] : Array ℕ).getD i.val 0 : ℕ)
def baseA (k : Fin 2) : F := if k.val=0 then 966 else 949
def baseB (k : Fin 2) : F := if k.val=0 then 832 else 163
def left (i : Fin 2 × Fin 5) : F := rho i.2 * baseA i.1
def right (i : Fin 2 × Fin 5) : F := rho i.2 * baseB i.1
def root (b : Bool × (Fin 2 × Fin 5)) : F := if b.1 then right b.2 else left b.2
def leftInv (i : Fin 2 × Fin 5) : F :=
  ((#[297,446,301,656,342,865,993,471,728,6] : Array ℕ).getD (5*i.1.val+i.2.val) 0 : ℕ)
theorem left_inv (i : Fin 2 × Fin 5) : (left i)⁻¹ = leftInv i :=
  inv_eq_of_mul_eq_one_right ((show ∀ j : Fin 2 × Fin 5, left j * leftInv j=1 by decide) i)
def rightInv (i : Fin 2 × Fin 5) : F :=
  ((#[524,670,617,958,294,451,526,268,618,179] : Array ℕ).getD (5*i.1.val+i.2.val) 0 : ℕ)
theorem right_inv (i : Fin 2 × Fin 5) : (right i)⁻¹ = rightInv i :=
  inv_eq_of_mul_eq_one_right ((show ∀ j : Fin 2 × Fin 5, right j * rightInv j=1 by decide) i)
-- The affine sextic, and determinant of the two tangent vectors, in §13.6.
def f (s : F) : F := s^4+s⁻¹
def g (s : F) : F := 89*s^3+(s⁻¹)^2
def df (s : F) : F := 4*s^3-(s⁻¹)^2
def dg (s : F) : F := 267*s^2-2*(s⁻¹)^3
def jac (a b : F) : F := dg a * df b - df a * dg b

theorem roots_fifth : ∀ i : Fin 5, rho i ^ 5 = 1 := by decide
theorem roots_distinct : Function.Injective rho := by
  exact fun i j => (show ∀ i j : Fin 5, rho i = rho j → i=j by decide) i j

theorem nonzero20 : ∀ t : Bool × (Fin 2 × Fin 5), root t ≠ 0 := by decide
theorem square20_distinct : Function.Injective (fun t : Bool × (Fin 2 × Fin 5) => (root t)^2) := by
  exact fun i j => (show ∀ i j : Bool × (Fin 2 × Fin 5), (root i)^2 = (root j)^2 → i=j by decide) i j
theorem marked_pairs : ∀ i : Fin 2 × Fin 5,
    f (left i) = f (right i) ∧ g (left i) = g (right i) ∧
    jac (left i) (right i) = (if i.1.val=0 then 978 else 714) := by
  simp only [f,g,jac,df,dg,left_inv,right_inv]
  decide
theorem ten_images : Function.Injective (fun i : Fin 2 × Fin 5 => (f (left i),g (left i))) := by
  exact fun i j => (show ∀ i j : Fin 2 × Fin 5, (f (left i),g (left i)) =
    (f (left j),g (left j)) → i=j by
    simp only [f,g,left_inv]
    decide) i j

/-- Actual five translates separate the five signed character components, over the residual
field. This does not assert that the geometric evaluation maps already have the claimed ranks. -/
theorem fourier_separates (v : Fin 5 → F) :
    (∀ i : Fin 5, (∑ j : Fin 5, rho i ^ (j.val) * v j) = 0) ↔ v=0 := by
  constructor
  · exact Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero roots_distinct
  · rintro rfl
    simp

/-- The four shifted branches of Proposition 13.2 are distinct from the direct jets in Appendix
A.3. The exponent −2w uses inverses in the residue field. -/
def shiftedMatrix (w : ℕ) : Matrix (Fin 2 × Fin 5) (Fin (3*w+1)) F :=
 fun i j => (left i + 1)^(2*j.val) * ((left i)⁻¹)^(2*w) -
            (right i + 1)^(2*j.val) * ((right i)⁻¹)^(2*w)
end PaperIFiveSextic
