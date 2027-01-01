import BiranIINativeIsoGroundGlobalSections
import BiranIINativeClosedLineDiagram
import BiranIINativeClosedIdealLineExact

/-! Canonical transport of the actual closed restriction square along
a change of names by genuine scheme isomorphisms. The original
adjunction units, not arbitrary linear equivalences, determine the square.
Epi of the closed unit follows from the actual native cofinal-frame exact row. -/
namespace BiranII.NativeClosedLineSourceIso
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeIsoUniversalQuotientLift
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeClosedIdealLineExact
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeClosedLineIsoOfSourceIso
    {X Y Z : Scheme.{u}} (e : Z ≅ Y) (j : Y ⟶ X) (M : X.Modules) :
    nativePushPullLine j M ≅ nativePushPullLine (e.hom ≫ j) M :=
  (pushforward j).mapIso (nativeActualIsoPushPullUnit e ((pullback j).obj M)) ≪≫
    (pushforwardComp e.hom j).app ((pullback e.hom).obj ((pullback j).obj M)) ≪≫
    (pushforward (e.hom ≫ j)).mapIso ((pullbackComp e.hom j).app M)

theorem nativeClosedLineIsoOfSourceIso_hom
    {X Y Z : Scheme.{u}} (e : Z ≅ Y) (j : Y ⟶ X) (M : X.Modules) :
    (nativeClosedLineIsoOfSourceIso e j M).hom =
      nativePushPullLineCompositeRestriction j e.hom M := rfl

theorem nativeClosedLineIsoOfSourceIso_unit
    {X Y Z : Scheme.{u}} (e : Z ≅ Y) (j : Y ⟶ X) (M : X.Modules) :
    nativePushPullLineUnit j M ≫ (nativeClosedLineIsoOfSourceIso e j M).hom =
      nativePushPullLineUnit (e.hom ≫ j) M := by
  rw [nativeClosedLineIsoOfSourceIso_hom,nativePushPullLineCompositeRestriction_unit]

theorem actual_native_closed_line_source_iso_square
    {X B C R T : Scheme.{u}} (j : C ⟶ X) (i : R ⟶ X)
    (f : R ⟶ C) (hf : f ≫ j = i)
    (eB : B ≅ C) (eT : T ≅ R) (n : T ⟶ B)
    (hn : n ≫ (eB.hom ≫ j) = eT.hom ≫ i)
    (M : X.Modules) [Epi (nativePushPullLineUnit j M)] :
    (nativeClosedLineIsoOfSourceIso eB j M).hom ≫
      nativePushPullLineRestrictionOfTriangle (eB.hom ≫ j) n (eT.hom ≫ i) hn M =
    nativePushPullLineRestrictionOfTriangle j f i hf M ≫
      (nativeClosedLineIsoOfSourceIso eT i M).hom := by
  apply (cancel_epi (nativePushPullLineUnit j M)).mp
  rw [← Category.assoc,nativeClosedLineIsoOfSourceIso_unit,
    nativePushPullLineRestrictionOfTriangle_unit]
  rw [← Category.assoc,nativePushPullLineRestrictionOfTriangle_unit,
    nativeClosedLineIsoOfSourceIso_unit]

theorem actual_native_closed_line_source_iso_square_of_cofinal
    {X B R T : Scheme.{u}} (J : X.IdealSheafData) (i : R ⟶ X)
    (f : R ⟶ J.subscheme) (hf : f ≫ J.subschemeι = i)
    (eB : B ≅ J.subscheme) (eT : T ≅ R) (n : T ⟶ B)
    (hn : n ≫ (eB.hom ≫ J.subschemeι) = eT.hom ≫ i)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    (nativeClosedLineIsoOfSourceIso eB J.subschemeι M).hom ≫
      nativePushPullLineRestrictionOfTriangle (eB.hom ≫ J.subschemeι) n (eT.hom ≫ i) hn M =
    nativePushPullLineRestrictionOfTriangle J.subschemeι f i hf M ≫
      (nativeClosedLineIsoOfSourceIso eT i M).hom := by
  obtain ⟨h,hExact⟩ := actual_native_closed_ideal_line_shortExact J M hM
  let _ : Epi (nativePushPullLineUnit J.subschemeι M) := hExact.epi_g
  exact actual_native_closed_line_source_iso_square J.subschemeι i f hf eB eT n hn M

end
end BiranII.NativeClosedLineSourceIso
