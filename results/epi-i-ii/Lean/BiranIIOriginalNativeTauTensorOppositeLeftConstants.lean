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

local notation "l" => (tauTensorLeft (k := k) d)
variable (hJ : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
  nativePrunedTauLocalizedCentre (k := k) d) (hx : (Polynomial.X : Polynomial A) ∈ J)
variable (ha : ∀ a : Fin 2, Polynomial.C (coord (MvPolynomial.X a)) ∈ J)
variable (hD : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)
local notation "F" => (nativePrunedAffineTauToTensor (k := k) d J hJ hx)
local notation "R" => (nativeTensorToPrunedAffine J d coord ha hD)

theorem native_pruned_tau_forward_reverse_on_left_constants :
    (((F).comp R).comp ((l).comp MvPolynomial.C)) =
      (l).comp (MvPolynomial.C : Polynomial k →+* Q) := by
  let w : E →+* E := (F).comp R
  let u₀ : Polynomial A →+* E := nativeTauTensorCoeff (k := k) d
  let p₀ : Polynomial k →+* Polynomial A := Polynomial.mapRingHom (algebraMap k A)
  let c₀ : Polynomial k →+* E := (l).comp MvPolynomial.C
  have hU : w.comp u₀ = u₀ :=
    native_pruned_tau_forward_reverse_on_native_coeff J d coord hJ hx ha hD
  have hC : u₀.comp p₀ = c₀ := native_forward_coefficient_preserves_all_parameter d coord hD
  have hFix : w.comp (u₀.comp p₀) = u₀.comp p₀ :=
    congrArg (fun h : Polynomial A →+* E => h.comp p₀) hU
  change w.comp c₀ = c₀
  exact (congrArg (fun h : Polynomial k →+* E => w.comp h) hC.symm).trans (hFix.trans hC)

end
end BiranII.OriginalNativeTauTensorEquiv
