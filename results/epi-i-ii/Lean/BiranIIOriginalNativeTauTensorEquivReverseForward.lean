import BiranIIOriginalNativeTauTensorForwardCoefficient
import BiranIIOriginalNativeTauTensorCoefficientRoundtrip
import BiranIIOriginalNativePrunedTauUniqueness

/-! The exact native reverse-forward composite, assembled only from full
coefficient equalities and the native-only uniqueness provider. -/
namespace BiranII.OriginalNativeTauTensorEquiv
open BiranII.OriginalNativeTauTensorCoefficientRoundtrip BiranII.OriginalNativePrunedTauUniqueness
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

local instance (k : Type u) [Field k] :
    Algebra (AxisPolynomial k) (RelativeRatios k) := (scaledAxisMap k).toAlgebra

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (J : Ideal (Polynomial A)) (d : A) (coord : AxisPolynomial k →ₐ[k] A)
local notation "P" => AxisPolynomial k
local notation "Q" => RelativeRatios k
local notation "T" => (Polynomial.X : Polynomial A)
local notation "H" => Ideal.affineBlowup J T (Localization.Away T)
local notation "i" => (algebraMap (Polynomial A) H)
local notation "m" => (i (Polynomial.C d))
local notation "N" => Localization.Away m
local notation "j" => (algebraMap H N)
local notation "D" => Localization.Away d
local notation "E" => Q ⊗[P] D

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]
variable [Module.Flat (MvPolynomial (Fin 2) k) (Localization.Away d)]

variable (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
  nativePrunedTauLocalizedCentre (k := k) d) (hx : (Polynomial.X : Polynomial A) ∈ J)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)
local notation "F" => (nativePrunedAffineTauToTensor (k := k) d J hJ hx)
local notation "R" => (nativeTensorToPrunedAffine J d coord ha hD)


theorem native_pruned_tau_reverse_forward :
    (R).comp F = RingHom.id N := by
  let F₀ : N →+* E := F
  let G₀ : E →+* N := R
  let c : Polynomial A →+* N := (j).comp i
  let u₀ : Polynomial A →+* E := nativeTauTensorCoeff (k := k) d
  have hF : F₀.comp c = u₀ := native_pruned_tau_tensor_preserves_coeff_hom J d hJ hx
  have hG : G₀.comp u₀ = c := native_reverse_preserves_all_old_coefficients J d coord ha hD
  refine actual_pruned_tau_endomorphism_of_coefficient J d (G₀.comp F₀) ?_
  change G₀.comp (F₀.comp c) = c
  exact (congrArg (fun b : Polynomial A →+* E => G₀.comp b) hF).trans hG

end
end BiranII.OriginalNativeTauTensorEquiv
