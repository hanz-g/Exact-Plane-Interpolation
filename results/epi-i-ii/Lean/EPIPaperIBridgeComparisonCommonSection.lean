import EPIPaperIBridgeComparisonOldLeg

/-! Carry a section to both legs over the same base point -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
variable {A : Y.Modules} (e : b = s ≫ p) (F : (pb p).obj M ⟶ A)
open MonoidalCategory
variable (J : X.IdealSheafData)
variable (r : 𝟙_ X.Modules ⟶ M)

def take {X Y : Scheme.{u}} (p : Y ⟶ X) {M : X.Modules} (r : 𝟙_ X.Modules ⟶ M) :
    𝟙_ Y.Modules ⟶ (pb p).obj M :=
  (pullbackObjUnitIso p).inv ≫ (pb p).map r

theorem take_via : take b r ≫ (via e M).hom = take s (take p r) := by
  have h : (pullbackObjUnitIso b).inv ≫ (via e (𝟙_ X.Modules)).hom =
      (pullbackObjUnitIso s).inv ≫ (pb s).map (pullbackObjUnitIso p).inv := by
    apply (cancel_mono ((pb s).map (pullbackObjUnitIso p).hom ≫ (pullbackObjUnitIso s).hom)).mp
    rw [Category.assoc,via_unit,Iso.inv_hom_id,Category.assoc,
      ← Category.assoc ((pb s).map _),← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,
      Category.id_comp,Iso.inv_hom_id]
  rw [take,take,take,Category.assoc,← via_map,← Category.assoc,h,
    Category.assoc,Functor.map_comp]

theorem take_comp (u : M ⟶ N) : take p (r ≫ u) = take p r ≫ (pb p).map u := by
  rw [take,take,Functor.map_comp,Category.assoc]

theorem take_leg : take b r ≫ leg e F = take s (take p r ≫ F) := by
  rw [leg,← Category.assoc,take_via e]
  rw [take_comp (p:=s) (take p r) F]

theorem take_zero : take p (0 : 𝟙_ X.Modules ⟶ M) = 0 := by
  rw [take,Functor.map_zero,CategoryTheory.Limits.comp_zero]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
