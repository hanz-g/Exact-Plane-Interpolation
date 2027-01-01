import EPIPaperIBridgeComparisonTrianglePullback

/-! A quotient on a blowup evaluated over a fixed base map and a further marked point -/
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

def leg : (pb b).obj M ⟶ (pb s).obj A :=
  (via e M).hom ≫ (pb s).map F

theorem leg_comp (d : v = t ≫ b) (c : w = t ≫ s) (u : v = w ≫ p) :
    (via d M).hom ≫ (pb t).map (leg e F) = leg u F ≫ (via c A).hom := by
  rw [leg,leg,Functor.map_comp,← Category.assoc,via_assoc e d c u,
    Category.assoc,via_map,Category.assoc]

theorem leg_pre {D : X.Modules} (f : D ⟶ M) :
    (pb b).map f ≫ leg e F = leg e ((pb p).map f ≫ F) := by
  rw [leg,leg,Functor.map_comp,← Category.assoc,← via_map,Category.assoc]

theorem leg_epi [Epi F] : Epi (leg e F) := by
  unfold leg
  infer_instance

open MonoidalCategory

theorem via_unit :
    (via e (𝟙_ X.Modules)).hom ≫ (pb s).map (pullbackObjUnitIso p).hom ≫
      (pullbackObjUnitIso s).hom = (pullbackObjUnitIso b).hom := by
  subst b
  rw [via_refl,← pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso_self s p _ rfl]
  simp [pullbackCongr]
  exact Category.id_comp (pullbackObjUnitIso (s ≫ p)).hom

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
