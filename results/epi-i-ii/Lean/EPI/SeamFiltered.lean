import EPI.SeamCancellation
import EPI.SeamTranslate

/-! Weighted vanishing is multiplicative. Each occurrence of the second variable costs two powers of the endpoint axes. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {L Q : Bin (Rat K)}

def Filtration (n : ℕ) (L : Bin (Rat K)) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, Along (n+2*d 1) (L.coeff d)

theorem Filtration.add (l : Filtration m L) (v : Filtration m Q) : Filtration m (L+Q) := by
  intro d
  rw [AddMonoidAlgebra.coeff_add]
  exact (l d).add (v d)

theorem Filtration.mul (l : Filtration m L) (v : Filtration n Q) : Filtration (m+n) (L*Q) := by
  intro d
  rw [coeff_mul]
  apply Along.sum
  intro uv h
  obtain ⟨i,j⟩ := uv
  have p := mem_antidiagonal.mp h
  change i+j=d at p
  subst d
  rw [Finsupp.add_apply,show m+n+2*(i 1+j 1) = (m+2*i 1)+(n+2*j 1) by omega]
  exact (l i).mul (v j)

theorem Filtration.const (t : Along m a) : Filtration m (C a) := by
  intro d
  rw [coeff_C]
  split
  · subst d
    simpa using t
  exact Along.zero _

private theorem filtration_X (i : Fin 2) (t : Along (2 * i.val) a) :
    Filtration 0 (C a * X i) := by
  intro d
  rw [coeff_C_mul, coeff_X]
  split
  · subst d
    fin_cases i <;> simpa [Finsupp.single_apply] using t
  rw [mul_zero]
  exact Along.zero _

theorem Filtration.left (t : Along 0 a) : Filtration 0 (C a * X 0) :=
  filtration_X 0 t

theorem Filtration.right (t : Along 2 a) : Filtration 0 (C a * X 1) :=
  filtration_X 1 t

theorem Filtration.plug (l : Filtration 0 L) (r : Filtration 0 Q) (p : Bin K) :
    Filtration 0 (Bridge.plug L Q (MvPolynomial.map (scalar K) p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [map_C]
    simp only [Bridge.plug,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
      MvPolynomial.algebraMap_eq]
    exact Filtration.const (Along.regular (C c))
  | add f g y z => rw [map_add,map_add];exact y.add z
  | mul_X f i h =>
    rw [map_mul,map_mul,map_X]
    have t : Filtration 0 (Bridge.plug L Q (X i)) := by
      fin_cases i <;> simp [Bridge.plug,l,r]
    simpa using h.mul t

end
end EPI.Incidence.Coble.Seam
