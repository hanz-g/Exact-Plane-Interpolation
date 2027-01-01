import BiranIIOriginalNativeTauTensorOppositeLeftConstants
import BiranIIOriginalNativeTauTensorOppositeLocalizedRight

namespace BiranII.OriginalNativeTauTensorEquiv
open BiranII.OriginalNativeTauTensorCoefficientRoundtrip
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
local notation "D" => Localization.Away d
local notation "E" => Q ⊗[P] D

variable [Algebra (MvPolynomial (Fin 2) k) (Localization.Away d)]
variable [Module.Flat (MvPolynomial (Fin 2) k) (Localization.Away d)]

local notation "l" => (tauTensorLeft (k := k) d)
local notation "r" => (tauTensorRight (k := k) d)
variable (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
  nativePrunedTauLocalizedCentre (k := k) d) (hx : (Polynomial.X : Polynomial A) ∈ J)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)
local notation "F" => (nativePrunedAffineTauToTensor (k := k) d J hJ hx)
local notation "R" => (nativeTensorToPrunedAffine J d coord ha hD)

theorem native_pruned_tau_forward_reverse_on_axis (a : Fin 2) :
    ((F).comp R) (l (MvPolynomial.X a)) = l (MvPolynomial.X a) := by
  let w : E →+* E := (F).comp R
  let left₀ : Q →+* E := l
  let right₀ : D →+* E := r
  let t₀ : E := left₀ (MvPolynomial.C (Polynomial.X : Polynomial k))
  let x₀ : E := left₀ (MvPolynomial.X a)
  let y₀ : E := right₀ (algebraMap P D (MvPolynomial.X a))
  have hLeft : w.comp (left₀.comp (MvPolynomial.C : Polynomial k →+* Q)) =
      left₀.comp (MvPolynomial.C : Polynomial k →+* Q) :=
    native_pruned_tau_forward_reverse_on_left_constants J d coord hJ hx ha hD
  have hT : w t₀ = t₀ := RingHom.congr_fun hLeft Polynomial.X
  have hRight : w.comp right₀ = right₀ :=
    native_pruned_tau_forward_reverse_on_localized_right J d coord hJ hx ha hD
  have hY : w y₀ = y₀ := RingHom.congr_fun hRight (algebraMap P D (MvPolynomial.X a))
  have hXY : y₀ = t₀ * x₀ := native_tau_tensor_axis (k := k) d a
  have hMul : t₀ * w x₀ = t₀ * x₀ :=
    (congrArg (fun z : E => z * w x₀) hT.symm).trans
      ((map_mul w t₀ x₀).symm.trans
        ((congrArg w hXY.symm).trans (hY.trans hXY)))
  have hl : nativeTauTensorCoeff (k := k) d T = t₀ := native_tau_tensor_coeff_X (k := k) d
  have hReg : IsLeftRegular t₀ :=
    (congrArg IsLeftRegular hl).mp (native_tau_tensor_parameter_regular (k := k) d)
  exact hReg hMul

end
end BiranII.OriginalNativeTauTensorEquiv
