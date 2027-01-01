import BiranIINativePullbackTraceSectionsIso
import BiranIINativeAttachingLineImageIndependent

/-! The actual attaching restriction image is unchanged when the same
canonical projective-line arrow is read through an equal arrow and a
different genuine line isomorphism. This is the last local hRange
comparison: the global-seam-transported eAlt and actual top-jet line
eTrace are compared on the same original labelled P¹ and field. -/
namespace BiranII.NativeAttachingTraceRangeSameArrow
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativePullbackTraceSectionsIso BiranII.NativeAttachingLineImageIndependent
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "G" => (attachingGrading k)

theorem actual_native_attaching_trace_range_same_arrow
    {B R : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k))
    (rR : R ⟶ Spec (CommRingCat.of k)) (j : R ⟶ B) (hj : j ≫ rB = rR)
    (w w' : R ≅ Proj G) (h : w.hom = w'.hom)
    (hR : w'.hom ≫ Proj.toSpecCoeff (R := k) G = rR)
    (d : ℕ) (N : B.Modules)
    (e : (pullback j).obj N ≅ (pullback w.hom).obj (Proj.twistingSheaf G (d : ℤ)))
    (e' : (pullback j).obj N ≅ (pullback w'.hom).obj (Proj.twistingSheaf G (d : ℤ))) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let _ : R.Over (Spec (CommRingCat.of k)) := ⟨rR⟩
    let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
    let _ : j.IsOver (Spec (CommRingCat.of k)) := ⟨hj⟩
    let _ : w.hom.IsOver (Spec (CommRingCat.of k)) :=
      ⟨(congrArg (fun q => q ≫ Proj.toSpecCoeff (R := k) G) h).trans hR⟩
    let _ : w'.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
    let T := Proj.twistingSheaf G (d : ℤ)
    let A := (pullback j).obj N
    let U := nativeActualPushforwardGlobalSectionsEquiv k j A
    let F := nativePullbackTraceSectionsIso k w T e
    let F' := nativePullbackTraceSectionsIso k w' T e'
    let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit j N)
    (LinearMap.range g).map (U.trans F).toLinearMap =
      (LinearMap.range g).map (U.trans F').toLinearMap := by
  intro overB overR overP overJ overW overW' T A U F F' g
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  let _ : R.Over (Spec (CommRingCat.of k)) := overR
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := overP
  let _ : j.IsOver (Spec (CommRingCat.of k)) := overJ
  let _ : w.hom.IsOver (Spec (CommRingCat.of k)) := overW
  let _ : w'.hom.IsOver (Spec (CommRingCat.of k)) := overW'
  let eA : A ≅ (pullback w'.hom).obj T := e ≪≫ (pullbackCongr h).app T
  let F_A := nativePullbackTraceSectionsIso k w' T eA
  have hF : F.toLinearMap = F_A.toLinearMap :=
    LinearMap.ext fun s => (actual_native_pullback_trace_sections_iso_congr k w w' h T e s).symm
  let S := (LinearMap.range g).map U.toLinearMap
  have hInd : S.map F_A.toLinearMap = S.map F'.toLinearMap :=
    actual_native_attaching_line_image_independent k rR w' hR d A eA e' S
  change (LinearMap.range g).map (F.toLinearMap.comp U.toLinearMap) =
    (LinearMap.range g).map (F'.toLinearMap.comp U.toLinearMap)
  rw [Submodule.map_comp,Submodule.map_comp,hF]
  exact hInd

end
end BiranII.NativeAttachingTraceRangeSameArrow
