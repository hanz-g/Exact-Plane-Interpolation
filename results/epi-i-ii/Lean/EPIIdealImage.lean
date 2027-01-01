import EPISectionThroughIdeal

/-! The global section of a vector bundle is in the ideal twist precisely
when its restriction to the corresponding closed subscheme vanishes. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (M : X.Modules) (I : X.IdealSheafData)

theorem descends {N : X.Modules} (u : M ⟶ N) (s : Γ(M,⊤)) (h : u.app ⊤ s = 0) :
    (show 𝟙_ X.Modules ⟶ M from M.unitHomEquivTop.symm s) ≫ u = (0 : 𝟙_ X.Modules ⟶ N) := by
  apply N.unitHomEquivTop.injective
  refine (M.unitHomEquivTop_comp (M.unitHomEquivTop.symm s) u).trans ?_
  exact (congrArg (fun z => u.app ⊤ z) (M.unitHomEquivTop.apply_symm_apply s)).trans h

theorem lift_ideal (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj,⊤))
    (h : I.subschemeι.pullbackSections E.obj ⊤ s = 0) :
    ∃! r : Γ(E.obj ⊗ I.sheaf,⊤), (includeIdeal E.obj I).app ⊤ r = s := by
  let b : 𝟙_ X.Modules ⟶ E.obj := E.obj.unitHomEquivTop.symm s
  have e := descends _ ((pullbackPushforwardAdjunction I.subschemeι).unit.app E.obj) s h
  rw [← I.tensorPushforwardSubschemeHom_unit,← Category.assoc,← Category.assoc] at e
  have k : (b ≫ (ρ_ E.obj).inv) ≫ E.obj ◁ I.toPushforwardSubscheme = 0 := by
    apply (cancel_mono (I.tensorPushforwardSubschemeHom E.obj)).mp
    rw [Limits.zero_comp]
    exact e
  have q := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have := q.mono_f
  let a : 𝟙_ X.Modules ⟶ E.obj ⊗ I.sheaf := q.exact.lift (b ≫ (ρ_ E.obj).inv) k
  have u : a ≫ includeIdeal E.obj I = b := by
    rw [includeIdeal,← Category.assoc]
    have v : a ≫ E.obj ◁ I.sheafι = b ≫ (ρ_ E.obj).inv := q.exact.lift_f _ k
    rw [v,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ⟨(E.obj ⊗ I.sheaf).unitHomEquivTop a,?_,?_⟩
  · exact ((E.obj ⊗ I.sheaf).unitHomEquivTop_comp a (includeIdeal E.obj I)).symm.trans
      ((congrArg _ u).trans (E.obj.unitHomEquivTop.apply_symm_apply s))
  intro r hr
  apply (E.obj ⊗ I.sheaf).unitHomEquivTop.symm.injective
  refine Eq.trans ?_ ((E.obj ⊗ I.sheaf).unitHomEquivTop.symm_apply_apply a).symm
  have : Mono (E.obj ◁ I.sheafι) := q.mono_f
  have : Mono (includeIdeal E.obj I) := by unfold includeIdeal; infer_instance
  change ((show 𝟙_ X.Modules ⟶ E.obj ⊗ I.sheaf from
    (E.obj ⊗ I.sheaf).unitHomEquivTop.symm r)) = a
  apply (cancel_mono (includeIdeal E.obj I)).mp
  rw [u]
  apply E.obj.unitHomEquivTop.injective
  refine ((E.obj ⊗ I.sheaf).unitHomEquivTop_comp _ (includeIdeal E.obj I)).trans ?_
  refine (congrArg (fun z => (includeIdeal E.obj I).app ⊤ z)
    ((E.obj ⊗ I.sheaf).unitHomEquivTop.apply_symm_apply r)).trans ?_
  exact hr.trans (E.obj.unitHomEquivTop.apply_symm_apply s).symm

end
end EPI.Incidence.Coble.Hartogs
