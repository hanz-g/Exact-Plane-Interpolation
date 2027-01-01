import EPIHOnePullbackComp

/-! A single extension on the base of a family computes the
restricted boundary in every fibre. Only the induced coefficient
map on the fixed subscheme varies. The intervening pullback need
not be exact. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) {A : X.Modules}
variable {B : X.Modules} {M N : Y.Modules} {L : Z.Modules}

abbrev onCentre (D : ExtRow A B) (a : unitLine X ⟶ B)
    (i : Z ⟶ X) (r : (pullback i).obj A ⟶ L) : Cohomology L 1 :=
  cohomologyMap r 1 (i.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element a)))

theorem tower_map (c : (pullback f).obj A ⟶ M) (r : (pullback g).obj M ⟶ L)
    (x : Cohomology A 1) :
    cohomologyMap r 1 (g.cohomologyPullback M 1
      (cohomologyMap c 1 (f.cohomologyPullback A 1 x))) =
    cohomologyMap ((pullbackComp g f).inv.app A ≫ (pullback g).map c ≫ r) 1
      ((g ≫ f).cohomologyPullback A 1 x) := by
  rw [g.cohomologyPullback_cohomologyMap,← pull_comp_one f g x]
  rw [← Hmap_comp,← Hmap_comp]
  rw [(pullbackComp g f).hom_inv_id_app_assoc]

theorem tower (D : ExtRow A B) (a : unitLine X ⟶ B)
    (E : ExtRow M N) (b : unitLine Y ⟶ N)
    (φ : D.sc.map (pullback f) ⟶ E.sc)
    (h : (pullbackObjUnitIso f).inv ≫ (pullback f).map a ≫ φ.τ₃ = b)
    (r : (pullback g).obj M ⟶ L) :
    onCentre E b g r =
      onCentre D a (g ≫ f) ((pullbackComp g f).inv.app A ≫ (pullback g).map φ.τ₁ ≫ r) := by
  have hb : cohomologyMap φ.τ₁ 1 (f.cohomologyPullback A 1
      (cohomologyδ D.short 0 1 rfl (element a))) =
      cohomologyδ E.short 0 1 rfl (element b) := by
    refine (f.cohomologyMap_cohomologyPullback_cohomologyδ D.short E.short φ rfl
      (element a)).trans ?_
    change cohomologyδ E.short 0 1 rfl (cohomologyMap φ.τ₃ 0
      (f.cohomologyPullback B 0 (element a))) = _
    rw [pull_element,map_element,Category.assoc,h]
  unfold onCentre
  rw [← hb]
  exact tower_map f g φ.τ₁ r _

end
end EPI.ExtRow
