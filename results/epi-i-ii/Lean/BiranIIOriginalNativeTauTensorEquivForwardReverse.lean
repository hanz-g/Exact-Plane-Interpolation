import BiranIIOriginalNativeTauTensorOppositeAxes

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

theorem native_pruned_tau_forward_reverse :
    (F).comp R = RingHom.id E := by
  let w : E →+* E := (F).comp R
  let left₀ : Q →+* E := l
  let right₀ : D →+* E := r
  change w = RingHom.id E
  apply Algebra.TensorProduct.ringHom_ext
  · change w.comp left₀ = left₀
    apply MvPolynomial.ringHom_ext
    · intro p
      have h : w.comp (left₀.comp (MvPolynomial.C : Polynomial k →+* Q)) =
          left₀.comp (MvPolynomial.C : Polynomial k →+* Q) :=
        native_pruned_tau_forward_reverse_on_left_constants J d coord hJ hx ha hD
      exact RingHom.congr_fun h p
    · intro a
      exact native_pruned_tau_forward_reverse_on_axis J d coord hJ hx ha hD a
  · change w.comp right₀ = right₀
    exact native_pruned_tau_forward_reverse_on_localized_right J d coord hJ hx ha hD

end
end BiranII.OriginalNativeTauTensorEquiv
