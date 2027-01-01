import BiranIINativeCentralMultiSeam
import BiranIINativeCentralSameSeamVerticalRange
import BiranIINativeAttachingTraceTopLayerRange

/-! Real selected global vertical restriction image in the FIXED common
seam coefficient space, identified with the actual local top jet trace.
The seam line eC comes from the fixed old strict component. The local
eAlt is its true geometric pullback; the canonical hyperplane readback
ensures its image is the given native top-jet image. -/
namespace BiranII.NativeCentralSameSeamTopLayerRange
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeCentralMultiSeam BiranII.NativeCentralCommonSeamReadback
open BiranII.NativeFixedAttachingTraceTransport BiranII.NativePullbackTraceSectionsIso
open BiranII.NativeCentralSameSeamVerticalRange BiranII.NativeAttachingTraceTopLayerRange
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeAttachingTopLayerComparison BiranII.NativeTopJetTraceMotion
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v z
variable (k : Type u) [Field k] [Infinite k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (attachingGrading k)

theorem actual_native_central_same_seam_top_layer_range
    {X B E : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [B.Over (Spec (CommRingCat.of k))]
    {ι : Type v} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    (i : ι) [(J i).subscheme.Over (Spec (CommRingCat.of k))]
    [(I ⊔ J i).subscheme.Over (Spec (CommRingCat.of k))]
    [(J i).subschemeι.IsOver (Spec (CommRingCat.of k))]
    [(I ⊔ J i).subschemeι.IsOver (Spec (CommRingCat.of k))]
    (D : B.IdealSheafData) (eB : B ≅ (J i).subscheme) [eB.hom.IsOver (Spec (CommRingCat.of k))]
    (eR : D.subscheme ≅ (I ⊔ J i).subscheme)
    (h : D.subschemeι ≫ eB.hom = eR.hom ≫
      Scheme.IdealSheafData.inclusion (show J i ≤ I ⊔ J i from le_sup_right))
    (N : B.Modules) (eN : N ≅ (pullback eB.hom).obj ((pullback (J i).subschemeι).obj M))
    (b : B ⟶ E) (w : E ⟶ Proj GP)
    (wG : (I ⊔ J i).subscheme ≅ Proj GL)
    (hWG : wG.hom ≫ Proj.toSpecCoeff (R := k) GL =
      ((I ⊔ J i).subscheme ↘ Spec (CommRingCat.of k)))
    (hR : (eR ≪≫ wG).hom ≫ Proj.toSpecCoeff (R := k) GL =
      D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k)))
    (hRead : (eR ≪≫ wG).hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
      (D.subschemeι ≫ b) ≫ w)
    {μ : Type z} (s : Finset μ) (p : μ → k × k) (n : μ → ℕ) (d : ℕ)
    (eC : (pullback (I ⊔ J i).subschemeι).obj M ≅
      (pullback wG.hom).obj (Proj.twistingSheaf GL (d : ℤ)))
    (hTop : NativeCanonicalAttachingTopLayerComparison k (B ↘ Spec (CommRingCat.of k)) b w D N s p n d) :
    let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
    let _ : wG.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hWG⟩
    let T := Proj.twistingSheaf GL (d : ℤ)
    let U := nativeActualPushforwardGlobalSectionsEquiv k (I ⊔ J i).subschemeι
      ((pullback (I ⊔ J i).subschemeι).obj M)
    let G := nativePullbackTraceSectionsIso k wG T eC
    let P := nativeAttachingTraceBinaryLayerIso k d
    (LinearMap.range (nativeCentralVerticalMap k I J M i)).map ((U.trans G).trans P).toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) := by
  intro overP overW T U G P
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := overP
  let _ : wG.hom.IsOver (Spec (CommRingCat.of k)) := overW
  let rB : B ⟶ Spec (CommRingCat.of k) := B ↘ Spec (CommRingCat.of k)
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨D.subschemeι ≫ rB⟩
  let _ : D.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : (eR ≪≫ wG).hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
  let j₀ := Scheme.IdealSheafData.inclusion (show J i ≤ I ⊔ J i from le_sup_right)
  let e₀ := nativeClosedRestrictionAmbientIso (show J i ≤ I ⊔ J i from le_sup_right) M ≪≫ eC
  let eAlt := nativeFixedAttachingTraceIso eB eR D.subschemeι j₀ h eN wG T e₀
  let U' := nativeActualPushforwardGlobalSectionsEquiv k D.subschemeι ((pullback D.subschemeι).obj N)
  let F := nativePullbackTraceSectionsIso k (eR ≪≫ wG) T eAlt
  let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι N)
  have hSame : (LinearMap.range (nativeCentralVerticalMap k I J M i)).map (U.trans G).toLinearMap =
      (LinearMap.range g).map (U'.trans F).toLinearMap :=
    actual_native_central_same_seam_vertical_range k I (J i) M eB eR D.subschemeι h N eN wG T eC
  have hLayer := congrArg (fun Q : Submodule k Γ(T,⊤) => Q.map P.toLinearMap) hSame
  rw [← Submodule.map_comp,← Submodule.map_comp] at hLayer
  have hTarget : (LinearMap.range g).map ((U'.trans F).trans P).toLinearMap =
      LinearMap.range (topJetTrace (fun a : s => n a.val) (fun a : s => p a.val) d) :=
    actual_native_attaching_trace_top_layer_range k rB b w D N s p n d (eR ≪≫ wG) hR hRead eAlt hTop
  exact hLayer.trans hTarget

end
end BiranII.NativeCentralSameSeamTopLayerRange
