import BiranIIOriginalFirstTagOffCartesianGlue

/-! The two actual original first-Rees tag colimits. Once each literal
chart is identified over the actual product and the whole off-center
charts are cartesian, the checked original tag colimit descent gives
both maps. Dependent transport of inverse legs is done by the actual
tag equivalence, not by changing or choosing a chart. The two composites
are checked on every original colimit leg. -/
namespace BiranII.OriginalFirstTagTwoColimitIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstTagOffCartesianGlue
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
theorem actual_original_first_two_tag_colimit_iso_of_off_cartesian
    {X Y : Scheme.{u}} {ι : Type w}
    {U : ι → X.Opens} {W : X.Opens}
    {U' : ι → Y.Opens} {W' : Y.Opens}
    (F : FirstCenterTag U W ⥤ Scheme.{u}) [HasColimit F]
    (G : FirstCenterTag U' W' ⥤ Scheme.{u}) [HasColimit G]
    (q0 : colimit F ⟶ X) (q1 : colimit G ⟶ Y) (e : X ≅ Y)
    (σ : FirstCenterTag U W ≃ FirstCenterTag U' W')
    (z : ∀ a, F.obj a ≅ G.obj (σ a))
    (hBase : ∀ a, (z a).hom ≫ (colimit.ι G (σ a) ≫ q1) =
      (colimit.ι F a ≫ q0) ≫ e.hom)
    (a0 : F.obj (FirstCenterTag.off (U := U) (W := W) W le_rfl) ⟶ W.toScheme)
    [IsIso a0]
    (a1 : G.obj (FirstCenterTag.off (U := U') (W := W') W' le_rfl) ⟶ W'.toScheme)
    [IsIso a1]
    (hCart0 : IsPullback a0
      (colimit.ι F (FirstCenterTag.off (U := U) (W := W) W le_rfl)) W.ι q0)
    (hCart1 : IsPullback a1
      (colimit.ι G (FirstCenterTag.off (U := U') (W := W') W' le_rfl)) W'.ι q1)
    (hFact0 : ∀ R : {V : X.Opens // V ≤ W},
      ∃ t : F.obj ⟨Sum.inr R⟩ ⟶ W'.toScheme,
        t ≫ W'.ι = colimit.ι F ⟨Sum.inr R⟩ ≫ (q0 ≫ e.hom))
    (hFact1 : ∀ R : {V : Y.Opens // V ≤ W'},
      ∃ t : G.obj ⟨Sum.inr R⟩ ⟶ W.toScheme,
        t ≫ W.ι = colimit.ι G ⟨Sum.inr R⟩ ≫ (q1 ≫ e.inv)) :
    ∃ E : colimit F ≅ colimit G,
      (∀ a, colimit.ι F a ≫ E.hom = (z a).hom ≫ colimit.ι G (σ a)) ∧
      (∀ a, colimit.ι G (σ a) ≫ E.inv = (z a).inv ≫ colimit.ι F a) ∧
      E.hom ≫ q1 = q0 ≫ e.hom ∧ E.inv ≫ q0 = q1 ≫ e.inv := by
  let l (a : FirstCenterTag U W) : F.obj a ⟶ colimit G :=
    (z a).hom ≫ colimit.ι G (σ a)
  let r : ∀ b : FirstCenterTag U' W', G.obj b ⟶ colimit F :=
    Equiv.piCongrLeft (fun b => G.obj b ⟶ colimit F) σ
      (fun a => (z a).inv ≫ colimit.ι F a)
  have hr (a : FirstCenterTag U W) : r (σ a) = (z a).inv ≫ colimit.ι F a :=
    Equiv.piCongrLeft_apply_apply (fun b => G.obj b ⟶ colimit F) σ
      (fun a => (z a).inv ≫ colimit.ι F a) a
  have hL (a : FirstCenterTag U W) : l a ≫ q1 = colimit.ι F a ≫ (q0 ≫ e.hom) := by
    calc
      _ = (z a).hom ≫ (colimit.ι G (σ a) ≫ q1) := Category.assoc _ _ _
      _ = (colimit.ι F a ≫ q0) ≫ e.hom := hBase a
      _ = _ := Category.assoc _ _ _
  have hR (b : FirstCenterTag U' W') : r b ≫ q0 = colimit.ι G b ≫ (q1 ≫ e.inv) := by
    obtain ⟨a,rfl⟩ := σ.surjective b
    calc
      _ = ((z a).inv ≫ colimit.ι F a) ≫ q0 := congrArg (fun m => m ≫ q0) (hr a)
      _ = (z a).inv ≫ (colimit.ι F a ≫ q0) := Category.assoc _ _ _
      _ = ((z a).inv ≫ ((colimit.ι F a ≫ q0) ≫ e.hom)) ≫ e.inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = ((z a).inv ≫ ((z a).hom ≫ (colimit.ι G (σ a) ≫ q1))) ≫ e.inv :=
        congrArg (fun m => ((z a).inv ≫ m) ≫ e.inv) (hBase a).symm
      _ = _ := by
        rw [← Category.assoc (z a).inv (z a).hom (colimit.ι G (σ a) ≫ q1),
          Iso.inv_hom_id, Category.id_comp, Category.assoc]
  have hFL (R : {V : X.Opens // V ≤ W}) :
      ∃ t : F.obj ⟨Sum.inr R⟩ ⟶ W'.toScheme,
        t ≫ W'.ι = l ⟨Sum.inr R⟩ ≫ q1 := by
    obtain ⟨t,ht⟩ := hFact0 R
    exact ⟨t,ht.trans (hL ⟨Sum.inr R⟩).symm⟩
  have hFR (R : {V : Y.Opens // V ≤ W'}) :
      ∃ t : G.obj ⟨Sum.inr R⟩ ⟶ W.toScheme,
        t ≫ W.ι = r ⟨Sum.inr R⟩ ≫ q0 := by
    obtain ⟨t,ht⟩ := hFact1 R
    exact ⟨t,ht.trans (hR ⟨Sum.inr R⟩).symm⟩
  obtain ⟨f,hf,hfq⟩ := actual_original_first_tag_colimit_desc_of_off_cartesian
    F q0 e.hom q1 a1 (colimit.ι G (FirstCenterTag.off W' le_rfl)) W'.ι hCart1 l hL hFL
  obtain ⟨g,hg,hgq⟩ := actual_original_first_tag_colimit_desc_of_off_cartesian
    G q1 e.inv q0 a0 (colimit.ι F (FirstCenterTag.off W le_rfl)) W.ι hCart0 r hR hFR
  have hfg : f ≫ g = 𝟙 (colimit F) := by
    apply colimit.hom_ext
    intro a
    calc
      _ = (colimit.ι F a ≫ f) ≫ g := (Category.assoc _ _ _).symm
      _ = l a ≫ g := congrArg (fun m => m ≫ g) (hf a)
      _ = (z a).hom ≫ (colimit.ι G (σ a) ≫ g) := Category.assoc _ _ _
      _ = (z a).hom ≫ r (σ a) := congrArg (fun m => (z a).hom ≫ m) (hg (σ a))
      _ = (z a).hom ≫ ((z a).inv ≫ colimit.ι F a) :=
        congrArg (fun m => (z a).hom ≫ m) (hr a)
      _ = _ := by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  have hgf : g ≫ f = 𝟙 (colimit G) := by
    apply colimit.hom_ext
    intro b
    obtain ⟨a,rfl⟩ := σ.surjective b
    calc
      _ = (colimit.ι G (σ a) ≫ g) ≫ f := (Category.assoc _ _ _).symm
      _ = r (σ a) ≫ f := congrArg (fun m => m ≫ f) (hg (σ a))
      _ = ((z a).inv ≫ colimit.ι F a) ≫ f := congrArg (fun m => m ≫ f) (hr a)
      _ = (z a).inv ≫ (colimit.ι F a ≫ f) := Category.assoc _ _ _
      _ = (z a).inv ≫ l a := congrArg (fun m => (z a).inv ≫ m) (hf a)
      _ = (z a).inv ≫ ((z a).hom ≫ colimit.ι G (σ a)) := rfl
      _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  exact ⟨⟨f,g,hfg,hgf⟩, hf, (fun a => (hg (σ a)).trans (hr a)), hfq, hgq⟩

end
end BiranII.OriginalFirstTagTwoColimitIso
