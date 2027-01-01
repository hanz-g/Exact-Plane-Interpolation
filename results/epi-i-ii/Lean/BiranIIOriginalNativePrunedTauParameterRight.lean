import BiranIIOriginalNativePrunedTauParameter
import BiranIIOriginalNativePrunedTauRatioCartesian

namespace BiranII.OriginalNativePrunedTauParameterRight
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedTauRatioCartesian BiranII.OriginalNativePrunedTauParameter
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (J : Ideal (Polynomial A)) (d : A)
local notation "Xτ" => (Polynomial.X : Polynomial A)
local notation "H" => (J.affineBlowup Xτ (Localization.Away Xτ))
local notation "N" => (Localization.Away (algebraMap (Polynomial A) H (Polynomial.C d)))

abbrev originalNativePrunedParameterCoeff : Polynomial k →+* N :=
  ((algebraMap H N).comp (algebraMap (Polynomial A) H)).comp
    (Polynomial.mapRingHom (algebraMap k A))

variable (coord : AxisPolynomial k →ₐ[k] A)
variable (ha : ∀ j₀ : Fin 2, Polynomial.C (coord (MvPolynomial.X j₀)) ∈ J)
variable [Algebra (AxisPolynomial k) (Localization.Away d)]
variable (hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
  (algebraMap A (Localization.Away d)).comp coord.toRingHom)

include hD in
theorem actual_original_native_pruned_tau_ratio_parameter_right :
    originalNativePrunedTauRatioArrow J d coord ha ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Polynomial k →+* RelativeRatios k)) =
    Spec.map (@CommRingCat.ofHom (Polynomial k) N _ _ (originalNativePrunedParameterCoeff (k := k) J d)) := by
  let φ : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of (RelativeRatios k) :=
    CommRingCat.ofHom MvPolynomial.C
  let ψ : CommRingCat.of (RelativeRatios k) ⟶ CommRingCat.of N :=
    @CommRingCat.ofHom (RelativeRatios k) N _ _ (nativeTensorRatioCoeff J d coord ha)
  let f : CommRingCat.of (Polynomial k) ⟶ CommRingCat.of N :=
    @CommRingCat.ofHom (Polynomial k) N _ _ (originalNativePrunedParameterCoeff (k := k) J d)
  have hc : φ ≫ ψ = f :=
    CommRingCat.hom_ext (actual_native_tau_ratio_ring_parameter J d coord ha hD)
  change Spec.map ψ ≫ Spec.map φ = Spec.map f
  exact (Spec.map_comp φ ψ).symm.trans (congrArg Spec.map hc)

end
end BiranII.OriginalNativePrunedTauParameterRight
