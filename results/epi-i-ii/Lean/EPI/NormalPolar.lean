import EPI.NormalAffine

/-! The explicit quartic identity for each of the ten ordinary nodes restricts to a nonsingular mixed polar form on the actual marked affine chart. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

variable {P : K × K} {U W : Fin 2 → K}

abbrev Vec (K : Type*) := Fin 2 → K

def SplitPolar (P : K × K) (f : R K) :=
  ∃ (A B : Dual K (Vec K)) (b : K), b ≠ 0 ∧ Function.Surjective (A.prod B) ∧
    ∀ u v, polar (markCoordinate P) u v f = b * (A u * B v + A v * B u)

theorem restrict_pair {A B : Dual K (Fin 3 → K)} (x : A (planePoint P) = 0)
    (y : B (planePoint P) = 0) (i : Function.Surjective (A.prod B)) :
    Function.Surjective ((A.comp (up K)).prod (B.comp (up K))) := by
  intro w
  obtain ⟨v,rfl⟩ := i w
  obtain ⟨u,d⟩ := radial_projection P v
  refine ⟨u,?_⟩
  simp [d,x,y]

theorem split_polar [CharZero K] (e : FieldOfDefinition →+* K) (z : Equation (point e) F)
    (j : Ten) : SplitPolar (site (point e) j) (affine F) := by
  let P := site (point e) j
  let c := pointOn (point e) j 0
  have nz : c ≠ 0 := chart e j
  have a : mark (point e) (ordered j) = c • planePoint P := homogeneous e j
  obtain ⟨f,g,_,_,_,_,h,y,u,_⟩ := z.quartics (opens e) (point_solves e) (ordered j)
  let A := Image.diff (mark (point e) (ordered j)) f
  let B := Image.diff (mark (point e) (ordered j)) g
  have s : A (planePoint P) = 0 := by
    have l : A (mark (point e) (ordered j)) = 0 := by unfold A;rw [diff_euler y,h.vanF,mul_zero]
    rw [a,map_smul,smul_eq_mul] at l
    exact (mul_eq_zero.mp l).resolve_left nz
  have t : B (planePoint P) = 0 := by
    have l : B (mark (point e) (ordered j)) = 0 := by unfold B;rw [diff_euler u,h.vanG,mul_zero]
    rw [a,map_smul,smul_eq_mul] at l
    exact (mul_eq_zero.mp l).resolve_left nz
  obtain ⟨d,r,k⟩ := h.split (mark_zero z _) (diff_zero (mark_partials z (opens e) (point_solves e) _))
  refine ⟨A.comp (up K),B.comp (up K),d / c^4,div_ne_zero r (pow_ne_zero _ nz),
    restrict_pair s t h.independent,fun m n => ?_⟩
  rw [affine_polar,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ nz),mul_comm]
  have b := k (up K m) (up K n)
  conv_lhs at b => rw [a,polar_scale _ _ _ z.degree]
  exact b

end
end EPI.Incidence.Coble.Normal
