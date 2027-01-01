import EPIActualPullbackOpenFrame
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Actual restriction of pullback on opens, and the structure-ring
readback of a morphism whose genuine pullback is zero. These are used
for the old-component seam boundary, not for defining a new family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits (comp_zero zero_comp)
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u
variable {X Y : Scheme.{u}}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

/-- The canonical pullback-restriction comparison on the genuine
inverse-image open, as a natural isomorphism (not just on frames). -/
def restrictPullbackComparison (f : X ⟶ Y) (U : Y.Opens) :
    restrictFunctor U.ι ⋙ pullback (morphismRestrict f U) ≅
      pullback f ⋙ restrictFunctor (f ⁻¹ᵁ U).ι :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback U.ι) (pullback (morphismRestrict f U)) ≪≫
    pullbackComp (morphismRestrict f U) U.ι ≪≫
    pullbackCongr (morphismRestrict_ι f U) ≪≫
    (pullbackComp (f ⁻¹ᵁ U).ι f).symm ≪≫
    Functor.isoWhiskerLeft (pullback f) ((restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).symm)

private theorem restrictFunctor_map_zero {Z T : Scheme.{u}} (g : Z ⟶ T)
    [IsOpenImmersion g] (A B : T.Modules) :
    (restrictFunctor g).map (0 : A ⟶ B) = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext _ _
  intro s
  rfl

/-- Actual pullback-zero can be tested after restricting both sheaves to
the same actual smaller open and its true inverse image. -/
theorem pullback_restrict_map_eq_zero (f : X ⟶ Y) (U : Y.Opens)
    {A B : Y.Modules} (a : A ⟶ B) (h : (pullback f).map a = 0) :
    (pullback (morphismRestrict f U)).map ((restrictFunctor U.ι).map a) = 0 := by
  let C := restrictPullbackComparison f U
  have hnat :
      (pullback (morphismRestrict f U)).map ((restrictFunctor U.ι).map a) ≫ C.hom.app B =
        C.hom.app A ≫ (restrictFunctor (f ⁻¹ᵁ U).ι).map ((pullback f).map a) :=
    C.hom.naturality a
  have hR : (restrictFunctor (f ⁻¹ᵁ U).ι).map ((pullback f).map a) = 0 :=
    (congrArg (fun t => (restrictFunctor (f ⁻¹ᵁ U).ι).map t) h).trans
      (restrictFunctor_map_zero _ _ _)
  let _ : IsIso (C.hom.app B) := Iso.isIso_hom (C.app B)
  exact (cancel_mono (C.hom.app B)).1
    (hnat.trans ((congrArg (fun t => C.hom.app A ≫ t) hR).trans
      ((comp_zero (f := C.hom.app A)).trans (zero_comp (f := C.hom.app B)).symm)))

/-- If a morphism of the native structure module dies under the genuine
pullback, its value at 1 dies under the actual map of global functions. -/
theorem pullback_unit_end_value_zero (f : X ⟶ Y) (a : O Y ⟶ O Y)
    (h : (pullback f).map a = 0) :
    f.appTop ((O Y).unitHomEquivTop a) = 0 := by
  let _ : (SheafOfModules.pushforward.{u} (F := Opens.map f.base)
      f.toRingCatSheafHom).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint
  let R := pullbackPushforwardAdjunction f
  let c : (pullback f).obj (O Y) ⟶ O X := (EPI.ActualPullbackOpenFrame.pullbackUnitIso f).hom
  let v : O Y ⟶ (pushforward f).obj (O X) :=
    SheafOfModules.unitToPushforwardObjUnit (F := Opens.map f.base) f.toRingCatSheafHom
  have hc₀ : c = SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base)
      f.toRingCatSheafHom := EPI.ActualPullbackOpenFrame.pullbackUnitIso_hom f
  have hc : (R.homEquiv (O Y) (O X)) c = v :=
    (congrArg (R.homEquiv (O Y) (O X)) hc₀).trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (F := Opens.map f.base) f.toRingCatSheafHom)
  have hz : (pullback f).map a ≫ c = 0 :=
    (congrArg (fun t => t ≫ c) h).trans (zero_comp (f := c))
  have hz₀ : (R.homEquiv (O Y) (O X)) (0 : (pullback f).obj (O Y) ⟶ O X) = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have hav : a ≫ v = 0 :=
    (congrArg (fun t => a ≫ t) hc).symm.trans ((R.homEquiv_naturality_left a c).symm.trans
      ((congrArg (R.homEquiv (O Y) (O X)) hz).trans hz₀))
  have eval := congrArg (fun t : O Y ⟶ (pushforward f).obj (O X) =>
    Scheme.Modules.Hom.app (X := Y) t ⊤ (1 : Γ(Y,⊤))) hav
  exact eval

end EPI.ActualClosedBoundary
