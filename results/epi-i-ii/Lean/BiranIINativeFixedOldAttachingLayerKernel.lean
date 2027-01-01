import BiranIINativeFixedOldAttachingLayerMap
import BiranIINativeClosedLineSourceIso

/-! The kernel of the literal fixed old restriction is intrinsic to
the actual closed attaching curve, independent of its homogeneous
coefficient trivialization. The same old map is used by the corner. -/
namespace BiranII.NativeFixedOldAttachingLayerKernel
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeIsoGroundGlobalSections BiranII.NativePullbackTraceSectionsIso
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveGroundSections
open BiranII.NativeCentralFixedOuterLayerMap BiranII.NativeAttachingTraceTopLayerRange
open BiranII.NativeClosedLineSourceIso
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] [Infinite k]
local notation "GL" => (attachingGrading k)

theorem actual_native_fixed_old_attaching_layer_map_zero_iff
    {X R : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [R.Over (Spec (CommRingCat.of k))]
    (j : R ⟶ X) [j.IsOver (Spec (CommRingCat.of k))]
    (M : X.Modules) (d : ℕ) (w : R ≅ Proj GL)
    (hW : w.hom ≫ Proj.toSpecCoeff (R := k) GL = (R ↘ Spec (CommRingCat.of k)))
    (e : (pullback j).obj M ≅ (pullback w.hom).obj (Proj.twistingSheaf GL (d : ℤ)))
    (J : X.IdealSheafData) (a : R ≅ J.subscheme)
    (ha : a.hom ≫ J.subschemeι = j) (x : Γ(M,⊤)) :
    nativeFixedOldAttachingLayerMap k j M d w hW e x = 0 ↔
      nativeActualGroundSectionsMap k (nativePushPullLineUnit J.subschemeι M) x = 0 := by
  subst j
  let _ : (Proj GL).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) GL⟩
  let _ : w.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hW⟩
  let T := Proj.twistingSheaf GL (d : ℤ)
  let U := nativeActualPushforwardGlobalSectionsEquiv k (a.hom ≫ J.subschemeι)
    ((pullback (a.hom ≫ J.subschemeι)).obj M)
  let F := nativePullbackTraceSectionsIso k w T e
  let P := nativeAttachingTraceBinaryLayerIso k d
  let W := (U.trans F).trans P
  let Q := nativeClosedLineIsoOfSourceIso a J.subschemeι M
  let L := nativeActualModuleIsoGroundSections k Q
  let x₀ := nativeActualGroundSectionsMap k (nativePushPullLineUnit J.subschemeι M) x
  let x₁ := nativeActualGroundSectionsMap k (nativePushPullLineUnit (a.hom ≫ J.subschemeι) M) x
  have hQ : L x₀ = x₁ := by
    change Q.hom.app ⊤ ((nativePushPullLineUnit J.subschemeι M).app ⊤ x) =
      (nativePushPullLineUnit (a.hom ≫ J.subschemeι) M).app ⊤ x
    have hh := congrArg (fun f : M ⟶ nativePushPullLine (a.hom ≫ J.subschemeι) M => f.app ⊤ x)
      (nativeClosedLineIsoOfSourceIso_unit a J.subschemeι M)
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using hh
  change W x₁ = 0 ↔ x₀ = 0
  rw [← hQ]
  constructor
  · intro h
    apply L.injective
    apply W.injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero,map_zero]

end
end BiranII.NativeFixedOldAttachingLayerKernel
