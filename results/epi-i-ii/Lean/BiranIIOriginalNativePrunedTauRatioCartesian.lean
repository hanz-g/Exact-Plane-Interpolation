import BiranIIOriginalNativeTauTensorEquiv
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Cartesian comparison of the genuine native τ chart, using the exact two
arrows of its already proved tensor equivalence. -/
namespace BiranII.OriginalNativePrunedTauRatioCartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativeTauTensorEquiv
open scoped AlgebraicGeometry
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

local notation "R" => (nativeTensorToPrunedAffine J d coord ha hD)

def originalNativePrunedTauRatioArrow : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of Q) :=
  Spec.map (CommRingCat.ofHom (nativeTensorRatioCoeff J d coord ha))

def originalNativePrunedTauLocalizedCoeffArrow : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of D) :=
  Spec.map (CommRingCat.ofHom (nativePrunedLocalizedCoeff J d))

include hJ hx hD in
private theorem nativePrunedTauRatioRingPushout :
    IsPushout (@CommRingCat.ofHom P Q _ _ (scaledAxisMap k)) (@CommRingCat.ofHom P D _ _ (algebraMap P D))
      (@CommRingCat.ofHom Q N _ _ (nativeTensorRatioCoeff J d coord ha))
      (@CommRingCat.ofHom D N _ _ (nativePrunedLocalizedCoeff J d)) := by
  let e : CommRingCat.of E ≅ CommRingCat.of N :=
    (nativePrunedTauTensorEquiv J d coord hJ hx ha hD).symm.toCommRingCatIso
  have he : e.hom.hom = R := native_pruned_tau_tensor_equiv_inv J d coord hJ hx ha hD
  have hL : (@CommRingCat.ofHom Q E _ _ l) ≫ e.hom = @CommRingCat.ofHom Q N _ _ (nativeTensorRatioCoeff J d coord ha) := by
    apply CommRingCat.hom_ext
    change e.hom.hom.comp l = nativeTensorRatioCoeff J d coord ha
    exact (congrArg (fun h : E →+* N => h.comp l) he).trans
      (RingHom.ext (native_tensor_to_pruned_affine_left J d coord ha hD))
  have hR : (@CommRingCat.ofHom D E _ _ r) ≫ e.hom = @CommRingCat.ofHom D N _ _ (nativePrunedLocalizedCoeff J d) := by
    apply CommRingCat.hom_ext
    change e.hom.hom.comp r = nativePrunedLocalizedCoeff J d
    exact (congrArg (fun h : E →+* N => h.comp r) he).trans
      (RingHom.ext (native_tensor_to_pruned_affine_right J d coord ha hD))
  have H₀ : IsPushout (@CommRingCat.ofHom P Q _ _ (scaledAxisMap k)) (@CommRingCat.ofHom P D _ _ (algebraMap P D))
      (@CommRingCat.ofHom Q E _ _ l) (@CommRingCat.ofHom D E _ _ r) :=
    CommRingCat.isPushout_tensorProduct P Q D
  exact H₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (hL.trans (Category.id_comp _).symm) (hR.trans (Category.id_comp _).symm)

include hJ hx hD in
theorem actual_native_pruned_tau_ratio_cartesian :
    IsPullback (originalNativePrunedTauRatioArrow J d coord ha)
      (originalNativePrunedTauLocalizedCoeffArrow J d)
      (Spec.map (CommRingCat.ofHom (scaledAxisMap k)))
      (Spec.map (CommRingCat.ofHom (algebraMap P D))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (nativePrunedTauRatioRingPushout J d coord (hJ := hJ) (hx := hx) (ha := ha) (hD := hD))

end
end BiranII.OriginalNativePrunedTauRatioCartesian
