import BiranIINativeFiniteSchematicUnionLineRow
import BiranIINativeFiniteSchematicUnionLineSections
import BiranIINativeModuleProductSections

/-! Kernel exactness on every actual open of the original finite
schematic union, using its already-proved native section equalizer.
This does not assert surjectivity on the global sections. -/
namespace BiranII.NativeFiniteSchematicUnionLineKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeFiniteSchematicUnionLineRow
open BiranII.NativeFiniteSchematicUnionLineSections
open BiranII.NativeFiniteSchematicUnionLineSectionsInputs
open BiranII.NativeModuleProductSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ι : Type w} [Finite ι]
  (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
  (h : Pairwise (fun i j => J i ⊔ J j = ⊤))
  (hWhole : I ⊓ (⨅ i, J i) = ⊥)
  (M : X.Modules) (hM : HasNativeCofinalFrames M)

include h hWhole hM

theorem actual_native_union_joint_app_injective (U : X.Opens) :
    Function.Injective ((nativeUnionJointMap I J M).app U) := by
  intro a b hab
  let x := (nativePushPullLineUnit I.subschemeι M).app U a
  let y (i : ι) := (nativePushPullLineUnit (J i).subschemeι M).app U a
  have hc (i : ι) :
      (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app U x =
      (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app U (y i) :=
    (actual_closed_native_restriction_app_unit (show I ≤ I ⊔ J i from le_sup_left) M U a).trans
      (actual_closed_native_restriction_app_unit (show J i ≤ I ⊔ J i from le_sup_right) M U a).symm
  obtain ⟨w,_hw,hu⟩ :=
    (actual_finite_schematic_union_native_line_sections I J h hWhole M hM U x y).mp hc
  have h₀ : (nativePushPullLineUnit I.subschemeι M).app U b = x :=
    (actual_native_union_joint_none_app I J M U b).symm.trans
      ((congrArg (fun z : Γ(∏ᶜ nativeUnionComponent I J M,U) =>
        (Pi.π (nativeUnionComponent I J M) none).app U z) hab).symm.trans
        (actual_native_union_joint_none_app I J M U a))
  have h₁ (i : ι) : (nativePushPullLineUnit (J i).subschemeι M).app U b = y i :=
    (actual_native_union_joint_some_app I J M U b i).symm.trans
      ((congrArg (fun z : Γ(∏ᶜ nativeUnionComponent I J M,U) =>
        (Pi.π (nativeUnionComponent I J M) (some i)).app U z) hab).symm.trans
        (actual_native_union_joint_some_app I J M U a i))
  have ha : a = w := hu a ⟨rfl,fun _ => rfl⟩
  have hb : b = w := hu b ⟨h₀,h₁⟩
  exact ha.trans hb.symm

theorem actual_native_union_difference_app_exact (U : X.Opens) :
    Function.Exact ((nativeUnionJointMap I J M).app U)
      ((nativeUnionDifferenceMap I J M).app U) := by
  let _ : Small.{u} ι := native_union_finite_index_small ι
  let _ : Small.{u} (Option ι) := native_union_finite_index_small (Option ι)
  intro z
  constructor
  · intro hz
    let x := (Pi.π (nativeUnionComponent I J M) none).app U z
    let y (i : ι) := (Pi.π (nativeUnionComponent I J M) (some i)).app U z
    have hc (i : ι) :
        (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app U x =
        (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app U (y i) := by
      apply sub_eq_zero.mp
      rw [← actual_native_union_difference_app I J M U z i,hz,map_zero]
      rfl
    obtain ⟨s,hs,_⟩ :=
      (actual_finite_schematic_union_native_line_sections I J h hWhole M hM U x y).mp hc
    refine ⟨s,(actual_native_module_product_sections_bijective (nativeUnionComponent I J M) U).1 ?_⟩
    funext o
    cases o with
    | none => exact (actual_native_union_joint_none_app I J M U s).trans hs.1
    | some i => exact (actual_native_union_joint_some_app I J M U s i).trans (hs.2 i)
  · rintro ⟨s,rfl⟩
    apply (actual_native_module_product_sections_bijective (nativeUnionSeam I J M) U).1
    funext i
    simp only [actual_native_union_difference_app,actual_native_union_joint_none_app,
      actual_native_union_joint_some_app,actual_closed_native_restriction_app_unit,sub_self,map_zero]
    rfl

end
end BiranII.NativeFiniteSchematicUnionLineKernel
