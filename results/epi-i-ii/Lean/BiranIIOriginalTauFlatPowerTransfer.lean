import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic

/-! Exact coefficient and regularity transport through a flat extension of a
power quotient. In particular the base change here is NOT the parameter-zero cut. -/
namespace BiranII.OriginalTauFlatPowerTransfer
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u v
variable {P : Type u} (B : Type v) [CommRing P] [CommRing B] [Algebra P B]
variable (K : Ideal P)

private abbrev RQ := B ⧸ K.map (algebraMap P B)

theorem flat_power_quotient_coeff (a : P) :
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B K)
      (Ideal.Quotient.mk (K.map (algebraMap P B)) (algebraMap P B a)) =
      (1 : B) ⊗ₜ[P] Ideal.Quotient.mk K a := by
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  have hl : algebraMap P (B ⊗[P] (P ⧸ K)) a = (algebraMap P B a) ⊗ₜ[P] (1 : P ⧸ K) :=
    Algebra.TensorProduct.algebraMap_apply a
  have hr : algebraMap P (B ⊗[P] (P ⧸ K)) a =
      (1 : B) ⊗ₜ[P] (algebraMap P (P ⧸ K) a) := Algebra.TensorProduct.algebraMap_apply' a
  exact hl.symm.trans hr

theorem flat_extension_quotient_scalar_regular [Module.Flat P B] (a : P)
    (ha : IsLeftRegular (Ideal.Quotient.mk K a)) :
    IsLeftRegular (Ideal.Quotient.mk (K.map (algebraMap P B)) (algebraMap P B a)) := by
  let E := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B K
  let F : (P ⧸ K) →ₗ[P] RQ B K :=
    (E.symm.toLinearEquiv.restrictScalars P).toLinearMap.comp
      ((TensorProduct.mk P B (P ⧸ K)) 1)
  have hF : IsBaseChange B F :=
    IsBaseChange.of_equiv E.symm.toLinearEquiv (fun _ => rfl)
  have hS : IsSMulRegular (P ⧸ K) a := by
    intro x y hxy
    apply ha
    simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy
  have hB := IsSMulRegular.of_flat_of_isBaseChange hF hS
  intro x y hxy
  apply hB
  simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy

theorem flat_extension_each_power_scalar_regular [Module.Flat P B] (m : ℕ) (a : P)
    (ha : IsLeftRegular (Ideal.Quotient.mk (K^m) a)) :
    IsLeftRegular (Ideal.Quotient.mk ((K.map (algebraMap P B))^m) (algebraMap P B a)) := by
  have h := flat_extension_quotient_scalar_regular B (K^m) a ha
  rw [Ideal.map_pow] at h
  exact h

end
end BiranII.OriginalTauFlatPowerTransfer
