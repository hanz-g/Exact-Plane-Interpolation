import EPIActualNativeComparedPullbackFrameSection
import EPIActualNativeAmbientHomFrameValue

/-! Literal coefficient of a genuine morphism after functorial closed
pullback, in the same two compared pulled frames on a smaller open.
No arbitrary unit appears once the native input frames are fixed. -/
noncomputable section
namespace EPI.ActualHorizontalPullbackFrame
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_compared_pulled_Hom_coefficient
    {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules ⥤ X.Modules) (E : F ≅ pullback f)
    {A B : Y.Modules} (m : A ⟶ B) (U : Y.Opens) (T : X.Opens) (hT : T ≤ f ⁻¹ᵁ U)
    (a : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) :
    ambientNativeHomFrameCoefficient (F.map m) T
      (restrictNativeFrame (F.obj A) (homOfLE hT) (comparedPullbackFrame f U A (F.obj A) (E.app A) a))
      (restrictNativeFrame (F.obj B) (homOfLE hT) (comparedPullbackFrame f U B (F.obj B) (E.app B) b)) =
      f.appLE U T hT (ambientNativeHomFrameCoefficient m U a b) := by
  let a' := restrictNativeFrame (F.obj A) (homOfLE hT) (comparedPullbackFrame f U A (F.obj A) (E.app A) a)
  let b' := restrictNativeFrame (F.obj B) (homOfLE hT) (comparedPullbackFrame f U B (F.obj B) (E.app B) b)
  let s := ambientCompatibleFrameSection A U a
  let t := ambientCompatibleFrameSection B U b
  let s' := ambientCompatibleFrameSection (F.obj A) T a'
  let t' := ambientCompatibleFrameSection (F.obj B) T b'
  let r := ambientNativeHomFrameCoefficient m U a b
  let c := f.appLE U T hT r
  let sP := actualNativePullSectionLE f A U T hT s
  let tP := actualNativePullSectionLE f B U T hT t
  have ha : s' = (E.app A).inv.app T sP :=
    actual_compared_pullback_frame_section_on_smaller f U A (F.obj A) (E.app A) a T hT
  have hb : t' = (E.app B).inv.app T tP :=
    actual_compared_pullback_frame_section_on_smaller f U B (F.obj B) (E.app B) b T hT
  have hM : m.app U s = r • t := actual_native_ambient_Hom_frame_value m U a b
  have hN : (F.map m).app T ((E.app A).inv.app T sP) =
      (E.app B).inv.app T (((pullback f).map m).app T sP) :=
    (congrArg (fun z : (pullback f).obj A ⟶ F.obj B => z.app T sP) (E.inv.naturality m)).symm
  have hP : ((pullback f).map m).app T sP = c • tP :=
    (actual_native_pull_section_LE_map f m U T hT s).trans
      ((congrArg (actualNativePullSectionLE f B U T hT) hM).trans
        (actual_native_pull_section_LE_smul f B U T hT r t))
  have hF : (F.map m).app T s' = c • t' :=
    (congrArg ((F.map m).app T).hom ha).trans (hN.trans
      ((congrArg ((E.app B).inv.app T).hom hP).trans
        (((E.app B).inv.app_smul c tP).trans (congrArg (c • ·) hb.symm))))
  have hEq := (actual_native_ambient_Hom_frame_value (F.map m) T a' b').symm.trans hF
  let j : T ⟶ T := homOfLE le_rfl
  have hj : j = 𝟙 T := Subsingleton.elim _ _
  have hRes : (F.obj B).presheaf.map j.op t' = t' := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom ((F.obj B).presheaf.map_id (op T)) t'
  apply (ambientCompatibleFrameSection_bijective (F.obj B) T b' T le_rfl).injective
  change _ • (F.obj B).presheaf.map j.op t' = _ • (F.obj B).presheaf.map j.op t'
  rw [hRes]
  exact hEq

end EPI.ActualHorizontalPullbackFrame
