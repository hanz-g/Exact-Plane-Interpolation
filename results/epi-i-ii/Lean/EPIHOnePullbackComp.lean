import EPIDualNumberConormal

/-! Functoriality in degree one without flatness. Present a class
by a row with free rank-one quotient, which stays short exact
after any inverse image. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) {A : X.Modules}

theorem present_one (x : Cohomology A 1) :
    ∃ D : ExtRow A (unitLine X), cohomologyδ D.short 0 1 rfl (element (𝟙 (unitLine X))) = x := by
  let D := quotientRow A
  let _ : Injective D.E := inferInstanceAs (Injective (Injective.under A))
  obtain ⟨z,rfl⟩ := cohomologyδ_surjective D.short 0 1 rfl
    (inferInstanceAs (Subsingleton (Cohomology D.E 1))) x
  obtain ⟨a,rfl⟩ := (element_bijective _).surjective z
  exact ⟨D.along a,change_source D a⟩

theorem pull_boundary (D : ExtRow A (unitLine X)) :
    f.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element (𝟙 (unitLine X)))) =
      cohomologyδ (pull_exact D f) 0 1 rfl (element (pullbackObjUnitIso f).inv) := by
  have h := f.cohomologyMap_cohomologyPullback_cohomologyδ D.short (pull_exact D f)
    (𝟙 _) rfl (element (𝟙 (unitLine X)))
  have u : cohomologyMap (𝟙 ((pullback f).obj A)) 1 = AddMonoidHom.id _ :=
    cohomologyMap_id _ _
  have e : 𝟙 ((D.sc.map (pullback f)).X₃) =
      (pullbackObjUnitIso f).hom ≫ (pullbackObjUnitIso f).inv := (pullbackObjUnitIso f).hom_inv_id.symm
  refine (congrArg (fun t : Cohomology ((pullback f).obj A) 1 →+ _ =>
    t (f.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element (𝟙 (unitLine X)))))) u.symm).trans
    (h.trans (congrArg (cohomologyδ (pull_exact D f) 0 1 rfl) ?_))
  exact (congrArg (fun t => cohomologyMap t 0 (f.cohomologyPullback (unitLine X) 0
    (element (𝟙 (unitLine X))))) e).trans (pull_one f (pullbackObjUnitIso f).inv)

theorem unit_inv_comp :
    (pullbackObjUnitIso g).inv ≫ (pullback g).map (pullbackObjUnitIso f).inv ≫
      (pullbackComp g f).hom.app (unitLine X) = (pullbackObjUnitIso (g ≫ f)).inv := by
  apply (cancel_mono (pullbackObjUnitIso (g ≫ f)).hom).mp
  rw [Iso.inv_hom_id,← pullbackObjUnitIso_comp]
  rw [Category.assoc,Category.assoc]
  erw [(pullbackComp g f).hom_inv_id_app_assoc (unitLine X),← Functor.map_comp_assoc,
    Iso.inv_hom_id,(pullback g).map_id,Category.id_comp,Iso.inv_hom_id]

theorem pull_comp_one (x : Cohomology A 1) :
    cohomologyMap ((pullbackComp g f).hom.app A) 1
      (g.cohomologyPullback _ 1 (f.cohomologyPullback A 1 x)) =
      (g ≫ f).cohomologyPullback A 1 x := by
  obtain ⟨D,rfl⟩ := present_one x
  rw [pull_boundary f D,pull_boundary (g ≫ f) D]
  let φ : (D.sc.map (pullback f)).map (pullback g) ⟶ D.sc.map (pullback (g ≫ f)) :=
    ShortComplex.homMk ((pullbackComp g f).hom.app _) ((pullbackComp g f).hom.app _)
      ((pullbackComp g f).hom.app _) ((pullbackComp g f).hom.naturality D.i).symm
      ((pullbackComp g f).hom.naturality D.p).symm
  refine (g.cohomologyMap_cohomologyPullback_cohomologyδ (pull_exact D f)
    (pull_exact D (g ≫ f)) φ rfl (element (pullbackObjUnitIso f).inv)).trans ?_
  apply congrArg (cohomologyδ _ 0 1 rfl)
  change cohomologyMap ((pullbackComp g f).hom.app (unitLine X)) 0
    (g.cohomologyPullback _ _ (element (pullbackObjUnitIso f).inv)) = _
  rw [pull_element,map_element,Category.assoc,unit_inv_comp]

end
end EPI.ExtRow
