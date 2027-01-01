import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.CategoryTheory.Functor.Flat

/-! Transport a sheaf frame to the genuine inverse-image open and genuine
pullback, with no added monoidal or line-bundle import. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualPullbackOpenFrame
universe u
variable {X Y : Scheme.{u}}

private abbrev O (S : Scheme.{u}) : S.Modules := SheafOfModules.unit S.ringCatSheaf

private theorem ringedSiteRightAdjoint (f : X ⟶ Y) :
    (SheafOfModules.pushforward.{u} (F := Opens.map f.base) f.toRingCatSheafHom).IsRightAdjoint :=
  (pullbackPushforwardAdjunction f).isRightAdjoint

/-- The actual `f*O ≅ O` is Mathlib's canonical comparison, not another
pullback functor. Openness preimage on schemes is representably flat. -/
def pullbackUnitIso (f : X ⟶ Y) : (pullback f).obj (O Y) ≅ O X := by
  let _ : (Opens.map f.base).Final := final_of_representablyFlat (Opens.map f.base)
  let _ := ringedSiteRightAdjoint f
  have h : IsIso (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map f.base) f.toRingCatSheafHom
  exact @asIso _ _ _ _
    (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom) h

theorem pullbackUnitIso_hom (f : X ⟶ Y) :
    let _ := ringedSiteRightAdjoint f
    (pullbackUnitIso f).hom =
      SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom := rfl

/-- Exact open-pullback frame: restrict by the actual inverse image
inclusion, and transport by the original Cartesian square. -/
def pullbackOpenFrame (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    O (f ⁻¹ᵁ U).toScheme ≅ ((pullback f).obj M).restrict (f ⁻¹ᵁ U).ι := by
  let V := f ⁻¹ᵁ U
  let g := morphismRestrict f U
  exact (pullbackUnitIso g).symm ≪≫
    (pullback g).mapIso (e ≪≫ (restrictFunctorIsoPullback U.ι).app M) ≪≫
    (pullbackComp g U.ι).app M ≪≫
    (pullbackCongr (morphismRestrict_ι f U)).app M ≪≫
    ((pullbackComp V.ι f).app M).symm ≪≫
    ((restrictFunctorIsoPullback V.ι).app ((pullback f).obj M)).symm

end EPI.ActualPullbackOpenFrame
