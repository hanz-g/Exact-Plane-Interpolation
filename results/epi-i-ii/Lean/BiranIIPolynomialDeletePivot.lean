import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The model exceptional chart deletes only its pivot variable;
all other labels remain the same ratio coordinates. -/
namespace BiranII.PolynomialDeletePivot
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u v

variable {σ : Type v} {k : Type u} [CommRing k] (i : σ)
local notation "P" => (MvPolynomial σ k)
local notation "D" => (MvPolynomial {j : σ // j ≠ i} k)
local notation "I" => (Ideal.span ({MvPolynomial.X i} : Set P))


/-- Set the pivot to zero and retain every other variable with its original label. -/
def polynomialDeletePivot : P →ₐ[k] D :=
  open Classical in
  MvPolynomial.aeval (fun j => if h : j = i then 0 else MvPolynomial.X ⟨j, h⟩)

theorem polynomialDeletePivot_X (j : {j : σ // j ≠ i}) :
    polynomialDeletePivot (k := k) i (MvPolynomial.X j.val) = MvPolynomial.X j := by
  classical
  simp [polynomialDeletePivot, j.property]

theorem polynomialDeletePivot_surjective :
    Function.Surjective (polynomialDeletePivot (k := k) i) := by
  let r : D →ₐ[k] P := MvPolynomial.rename Subtype.val
  have hr : (polynomialDeletePivot (k := k) i).comp r = AlgHom.id k D := by
    apply MvPolynomial.algHom_ext
    intro j
    change polynomialDeletePivot (k := k) i (MvPolynomial.rename Subtype.val (MvPolynomial.X j)) =
      MvPolynomial.X j
    rw [MvPolynomial.rename_X]
    exact polynomialDeletePivot_X i j
  exact fun z => ⟨r z, DFunLike.congr_fun hr z⟩

theorem polynomialDeletePivot_ker :
    RingHom.ker (polynomialDeletePivot (k := k) i).toRingHom = I := by
  classical
  let r : D →ₐ[k] P := MvPolynomial.rename Subtype.val
  let s : P →ₐ[k] P :=
    MvPolynomial.aeval (fun j => if j ∈ ({i} : Set σ)ᶜ then MvPolynomial.X j else 0)
  have h : r.comp (polynomialDeletePivot (k := k) i) = s := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [polynomialDeletePivot, s, r]
    · simp [polynomialDeletePivot, s, r, hj]
  have hh : r.toRingHom.comp (polynomialDeletePivot (k := k) i).toRingHom = s.toRingHom :=
    congrArg AlgHom.toRingHom h
  have hinj : Function.Injective r.toRingHom :=
    MvPolynomial.rename_injective Subtype.val Subtype.val_injective
  have hK : Ideal.span (MvPolynomial.X '' ({i} : Set σ)) = RingHom.ker s.toRingHom :=
    MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := k) ({i} : Set σ)
  rw [Set.image_singleton] at hK
  exact ((RingHom.ker_comp_of_injective _ hinj).symm.trans
    (congrArg RingHom.ker hh)).trans hK.symm

def polynomialDeletePivotEquiv : P ⧸ I ≃+* D :=
  (Ideal.quotEquivOfEq (polynomialDeletePivot_ker (k := k) i).symm).trans
    (RingHom.quotientKerEquivOfSurjective (polynomialDeletePivot_surjective (k := k) i))

theorem polynomialDeletePivotEquiv_mk (x : P) :
    polynomialDeletePivotEquiv (k := k) i (Ideal.Quotient.mk I x) = polynomialDeletePivot i x := by
  rw [polynomialDeletePivotEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

end
end BiranII.PolynomialDeletePivot
