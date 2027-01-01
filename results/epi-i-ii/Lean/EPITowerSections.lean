import EPISectionOnReduction

/-! Two elementary composition laws for pullback of a coefficient
map to a fixed subscheme. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  {A B : X.Modules} {M N : Y.Modules} {L : Z.Modules}

theorem along_pre (r : (pullback g).obj M ⟶ L)
    (a : A ⟶ B) (c : (pullback f).obj B ⟶ M) :
    (pullback (g ≫ f)).map a ≫ alongTower f g r c =
      alongTower f g r ((pullback f).map a ≫ c) := by
  have h : (pullback (g ≫ f)).map a ≫ (pullbackComp g f).inv.app B =
    (pullbackComp g f).inv.app A ≫ (pullback g).map ((pullback f).map a) :=
    (pullbackComp g f).inv.naturality _
  unfold alongTower
  rw [← Category.assoc,h,Functor.map_comp,Category.assoc,Category.assoc]

theorem along_post (r : (pullback g).obj N ⟶ L)
    (a : M ⟶ N) (c : (pullback f).obj B ⟶ M) :
    alongTower f g r (c ≫ a) =
      alongTower f g ((pullback g).map a ≫ r) c := by
  unfold alongTower
  rw [Functor.map_comp,Category.assoc]

theorem section_tower (r : (pullback g).obj M ⟶ L)
    (a : unitLine X ⟶ B) (c : (pullback f).obj B ⟶ M) :
    (pullbackObjUnitIso g).inv ≫ (pullback g).map
      ((pullbackObjUnitIso f).inv ≫ (pullback f).map a ≫ c) ≫ r =
    (pullbackObjUnitIso (g ≫ f)).inv ≫ (pullback (g ≫ f)).map a ≫ alongTower f g r c := by
  rw [along_pre,← unit_inv_comp,Functor.map_comp]
  unfold alongTower
  simp only [Category.assoc]
  erw [(pullbackComp g f).hom_inv_id_app_assoc (unitLine X)]

end
end EPI.ExtRow
