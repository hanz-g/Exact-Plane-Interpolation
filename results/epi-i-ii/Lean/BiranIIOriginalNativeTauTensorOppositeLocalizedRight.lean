import BiranIIOriginalNativeTauTensorOppositeCoeff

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

local notation "r" => (tauTensorRight (k := k) d)
variable (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
  nativePrunedTauLocalizedCentre (k := k) d) (hx : (Polynomial.X : Polynomial A) ∈ J)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)
local notation "F" => (nativePrunedAffineTauToTensor (k := k) d J hJ hx)
local notation "R" => (nativeTensorToPrunedAffine J d coord ha hD)

theorem native_pruned_tau_forward_reverse_on_localized_right :
    ((F).comp R).comp r = r := by
  let w : E →+* E := (F).comp R
  let e₀ : D →+* E := r
  let s₀ : A →+* D := algebraMap A D
  let u₀ : Polynomial A →+* E := nativeTauTensorCoeff (k := k) d
  let c₀ : A →+* Polynomial A := Polynomial.C
  have hU : w.comp u₀ = u₀ :=
    native_pruned_tau_forward_reverse_on_native_coeff J d coord hJ hx ha hD
  have hC : u₀.comp c₀ = e₀.comp s₀ :=
    RingHom.ext (native_tau_tensor_coeff_C (k := k) d)
  have hFix : w.comp (u₀.comp c₀) = u₀.comp c₀ :=
    congrArg (fun h : Polynomial A →+* E => h.comp c₀) hU
  change w.comp e₀ = e₀
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  change w.comp (e₀.comp s₀) = e₀.comp s₀
  exact (congrArg (fun h : A →+* E => w.comp h) hC.symm).trans (hFix.trans hC)

end
end BiranII.OriginalNativeTauTensorEquiv
