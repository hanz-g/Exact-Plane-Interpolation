import BiranIINativeFixedOldAttachingLayerMap
import BiranIINativeAttachingTraceRangeSameArrow
import BiranIINativeAttachingTraceImage

/-! Read the actual local vertical attaching image in the fixed canonical
binary coefficient space.  The input line iso is allowed to be the
transported GLOBAL seam iso, but the map to the line is the identical
canonical hyperplane arrow. The output is the actual top-jet trace image,
not simply its rank. -/
namespace BiranII.NativeAttachingTraceTopLayerRange
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeAttachingTopLayerComparison BiranII.NativeRetainedBinaryFormEquiv
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneClosed
open BiranII.NativePullbackTraceSectionsIso BiranII.NativeAttachingTraceRangeSameArrow
open BiranII.NativeAttachingTraceImage BiranII.NativeTopJetTraceMotion
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (attachingGrading k)

theorem actual_native_attaching_trace_top_layer_range
    [Infinite k] {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k))
    (b : B ⟶ E) (w : E ⟶ Proj GP) (D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (d : ℕ)
    (eR : D.subscheme ≅ Proj GL)
    (hR : eR.hom ≫ Proj.toSpecCoeff (R := k) GL = D.subschemeι ≫ rB)
    (hRead : eR.hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
      (D.subschemeι ≫ b) ≫ w)
    (eTrace : (pullback D.subschemeι).obj L ≅
      (pullback eR.hom).obj (Proj.twistingSheaf GL (d : ℤ)))
    (hTop : NativeCanonicalAttachingTopLayerComparison k rB b w D L s p n d) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨D.subschemeι ≫ rB⟩
    let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
    let _ : D.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
    let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
    let T := Proj.twistingSheaf GL (d : ℤ)
    let U := nativeActualPushforwardGlobalSectionsEquiv k D.subschemeι ((pullback D.subschemeι).obj L)
    let F := nativePullbackTraceSectionsIso k eR T eTrace
    let P := nativeAttachingTraceBinaryLayerIso k d
    let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
    (LinearMap.range res).map ((U.trans F).trans P).toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) := by
  intro overB overR overP overJ overW T U F P res
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := overR
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := overP
  let _ : D.subschemeι.IsOver (Spec (CommRingCat.of k)) := overJ
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := overW
  obtain ⟨eR',hR',eTrace',_eB,hRead',_hValue,hImg⟩ :=
    actual_native_attaching_trace_image k rB b w D L s p n d hTop
  let jL := projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))
  let _ : IsClosedImmersion jL := projective_labelled_hyperplane_isClosedImmersion (k := k) (none : Option (Fin 2))
  have heq : eR.hom = eR'.hom := (cancel_mono jL).mp (hRead.trans hRead'.symm)
  let _ : eR'.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR'⟩
  let F' := nativePullbackTraceSectionsIso k eR' T eTrace'
  have hSame : (LinearMap.range res).map (U.trans F).toLinearMap =
      (LinearMap.range res).map (U.trans F').toLinearMap :=
    actual_native_attaching_trace_range_same_arrow k rB (D.subschemeι ≫ rB)
      D.subschemeι rfl eR eR' heq hR' d L eTrace eTrace'
  have hSameLayer := congrArg (fun Q : Submodule k Γ(T,⊤) => Q.map P.toLinearMap) hSame
  rw [← Submodule.map_comp,← Submodule.map_comp] at hSameLayer
  have hImage : (LinearMap.range res).map ((U.trans F').trans P).toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) := hImg
  exact hSameLayer.trans hImage

end
end BiranII.NativeAttachingTraceTopLayerRange
