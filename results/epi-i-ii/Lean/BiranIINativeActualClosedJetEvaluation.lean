import BiranIINativeActualPlaneHomogeneousSource
import BiranIINativePulledLineThreeComposition
import BiranIINativeAffineFrameGround
import BiranIINativeOriginalXZeroPulledTopFrame
import BiranIINativeXZeroAffineJetCoefficient
import EPIPaperICriticalProperRelativeProjectiveX0Affine
import BiranIINativeClosedLineDiagramCore

/-! One actual selected closed marked evaluation, on the exact actual
native line Q. With the true affine jet quotient scheme iso, its
native adjunction unit becomes actual polynomial dehomogenization
followed by the actual quotient hom, over k and on the same source
homogeneous section isomorphism. -/
namespace BiranII.NativeActualClosedJetEvaluation
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeActualPlaneHomogeneousSource BiranII.NativePulledLineComposition
open BiranII.NativePullbackTopUnitNaturality BiranII.NativeAffineFrameGround
open BiranII.NativeOriginalXZeroPulledTopFrame BiranII.NativeXZeroAffineJetCoefficient
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeClosedLineDiagram
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_closed_jet_evaluation_ground
    (k C : Type u) [Field k] [CommRing C] [Algebra k C] (d : ℕ)
    {E Z : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (a : E ⟶ Proj (planeGrading k)) [IsIso a]
    (hGround : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    (Q : E.Modules) (eQ : (pullback a).obj (Proj.twistingSheaf (planeGrading k) (d : ℤ)) ≅ Q)
    (i : Z ⟶ E) (b : Spec (CommRingCat.of C) ≅ Z)
    (h : MvPolynomial (Fin 2) k →ₐ[k] C)
    (hComp : b.hom ≫ (i ≫ a) = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ xZeroParameterization k) :
    ∃ e : Γ(nativePushPullLine i Q,⊤) ≃ₗ[k] C,
      ∀ F : planeGrading k d,
        e ((nativePushPullLineUnit i Q).app ⊤ (nativeActualPlaneHomogeneousSource k d a hGround Q eQ F)) =
          h (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
  let X := Spec (CommRingCat.of C)
  let L := Proj.twistingSheaf (planeGrading k) (d : ℤ)
  let rE := CategoryTheory.over E (Spec (CommRingCat.of k))
  let q := Spec.map (CommRingCat.ofHom h.toRingHom)
  let f := q ≫ xZeroParameterization k
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨i ≫ rE⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap k C))⟩
  let _ : i.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have hb : b.hom ≫ (i ≫ rE) = Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
    have hGround' : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) = rE := hGround
    rw [← hGround',← Category.assoc i a,← Category.assoc b.hom (i ≫ a),hComp,
      Category.assoc,xZeroParameterization_over_base,← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun r => h.commutes r
  let _ : b.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hb⟩
  let T := (pullback i).obj Q
  let R := (pullback b.hom).obj T
  let S := (pullback f).obj L
  let c : R ≅ S := nativeActualPulledLineThreeComposition a i b.hom L Q eQ ≪≫
    (pullbackCongr hComp).app L
  obtain ⟨e₀,h₀⟩ := actual_original_XZero_pulled_top_frame k d f
    (actual_XZero_affine_preimage_top k h.toRingHom)
  let e₁ := nativeActualPushforwardGlobalSectionsEquiv k i T
  let e₂ := nativeActualIsoPullbackGroundSections k b T
  let e₃ := nativeActualModuleIsoGroundSections k c
  let e₄ := nativeActualAffineFrameGroundEquiv k C S e₀
  let e := e₁.trans (e₂.trans (e₃.trans e₄))
  refine ⟨e,?_⟩
  intro F
  let s := Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F
  let z : Γ(Q,⊤) := nativeActualPlaneHomogeneousSource k d a hGround Q eQ F
  let z₁ : Γ(T,⊤) := ((pullbackPushforwardAdjunction i).unit.app Q).app ⊤ z
  let z₂ : Γ(R,⊤) := ((pullbackPushforwardAdjunction b.hom).unit.app T).app ⊤ z₁
  let z₃ : Γ(S,⊤) := ((pullbackPushforwardAdjunction f).unit.app L).app ⊤ s
  have hZ : z = eQ.hom.app ⊤ (((pullbackPushforwardAdjunction a).unit.app L).app ⊤ s) :=
    actual_native_plane_homogeneous_source_apply k d a hGround Q eQ F
  have hC : c.hom.app ⊤ z₂ = z₃ := by
    change ((pullbackCongr hComp).hom.app L).app ⊤
      ((nativeActualPulledLineThreeComposition a i b.hom L Q eQ).hom.app ⊤ z₂) = _
    have h₁ : (nativeActualPulledLineThreeComposition a i b.hom L Q eQ).hom.app ⊤ z₂ =
        ((pullbackPushforwardAdjunction (b.hom ≫ (i ≫ a))).unit.app L).app ⊤ s := by
      change (nativeActualPulledLineThreeComposition a i b.hom L Q eQ).hom.app ⊤
        (((pullbackPushforwardAdjunction b.hom).unit.app T).app ⊤
          (((pullbackPushforwardAdjunction i).unit.app Q).app ⊤ z)) = _
      rw [hZ]
      exact actual_native_pulled_line_three_composition_unit a i b.hom L Q eQ s
    rw [h₁]
    exact actual_native_pullback_top_unit_congr hComp L s
  have hFrame : e₀ z₃ = (f.appLE (XZeroOpen k) ⊤
      (actual_XZero_affine_preimage_top k h.toRingHom)).hom (xZeroScalar k F) := h₀ F
  have hCoeff := actual_XZero_affine_jet_coefficient k h.toRingHom F
  have hOut : e₄ z₃ = h (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
    change (Scheme.ΓSpecIso (CommRingCat.of C)).hom (e₀ z₃) = _
    rw [hFrame,hCoeff]
    exact congrArg (fun m : CommRingCat.of C ⟶ CommRingCat.of C =>
      m (h (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val))) (Scheme.ΓSpecIso (CommRingCat.of C)).inv_hom_id
  change e₄ (c.hom.app ⊤ z₂) = _
  rw [hC]
  exact hOut

end
end BiranII.NativeActualClosedJetEvaluation
