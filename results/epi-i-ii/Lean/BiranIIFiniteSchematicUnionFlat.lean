import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Finite schematic union is stable under flat base change.  The proof uses the compact
coproduct arrow and its pulled-back open cover, not an arbitrary comap-inf assertion. -/
namespace BiranII.FiniteSchematicUnionFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u w

private theorem quasiCompact_of_finite_source_openCover
    {X Y : Scheme.{u}} (f : X ⟶ Y) (O : X.OpenCover) [Finite O.I₀]
    (h : ∀ i : O.I₀, QuasiCompact (O.f i ≫ f)) :
    QuasiCompact f := by
  constructor
  intro U ho hc
  have heq : f ⁻¹' U = ⋃ i : O.I₀, O.f i '' ((O.f i ≫ f) ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,y,rfl⟩ := O.exists_eq x
      exact Set.mem_iUnion.mpr ⟨i,y,by simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
      simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hy
  rw [heq]
  apply isCompact_iUnion
  intro i
  let _ : QuasiCompact (O.f i ≫ f) := h i
  exact (QuasiCompact.isCompact_preimage (f := O.f i ≫ f) U ho hc).image (O.f i).continuous

theorem finite_schematic_union_flat_base_change
    {σ : Type w} [Finite σ] [Small.{u} σ]
    {Y Y' : Scheme.{u}} (P : σ → Scheme.{u}) (m : ∀ i, P i ⟶ Y)
    [hm : ∀ i, QuasiCompact (m i)]
    (h : (⨅ i, (m i).ker) = (⊥ : Y.IdealSheafData))
    (a : Y' ⟶ Y) [Flat a] :
    (⨅ i, (pullback.fst a (m i)).ker) = (⊥ : Y'.IdealSheafData) := by
  let q : (∐ P) ⟶ Y := Sigma.desc m
  let O : (∐ P).OpenCover := AlgebraicGeometry.sigmaOpenCover P
  let _ : Finite O.I₀ := show Finite σ from inferInstance
  have ho (i : σ) : O.f i ≫ q = m i := Sigma.ι_comp_desc m i
  have hqc (i : σ) : QuasiCompact (O.f i ≫ q) := (ho i).symm ▸ hm i
  let _ : QuasiCompact q := quasiCompact_of_finite_source_openCover q O hqc
  have hker : (⨅ i : σ, (m i).ker) = q.ker := by
    have hg : (fun i : σ => (m i).ker) = fun i : σ => (O.f i ≫ q).ker :=
      funext fun i => congrArg (fun (e : P i ⟶ Y) => e.ker) (ho i).symm
    exact (congrArg (fun g : σ → Y.IdealSheafData => ⨅ i, g i) hg).trans
      (q.iInf_ker_openCover_map_comp O)
  let _ : IsSchemeTheoreticallyDominant q := ⟨hker.symm.trans h⟩
  let a₀ := pullback.fst q a
  let b₀ := pullback.snd q a
  let O' : (pullback q a).OpenCover := O.pullback₁ a₀
  let _ : QuasiCompact b₀ := inferInstanceAs (QuasiCompact (pullback.snd q a))
  let _ : IsSchemeTheoreticallyDominant b₀ :=
    IsSchemeTheoreticallyDominant.pullbackSnd q a
  have hk (i : σ) : (O'.f i ≫ b₀).ker = (pullback.fst a (m i)).ker := by
    have h₁ : IsPullback (O'.f i) (O.pullbackHom a₀ i) a₀ (O.f i) :=
      IsPullback.of_hasPullback a₀ (O.f i)
    have h₂ : IsPullback b₀ a₀ a q := (IsPullback.of_hasPullback q a).flip
    have H : IsPullback (O'.f i ≫ b₀) (O.pullbackHom a₀ i) a (m i) := by
      rw [← ho i]
      exact h₁.paste_horiz h₂
    exact (congrArg (fun (g : O'.X i ⟶ Y') => g.ker) H.isoPullback_hom_fst.symm).trans
      (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom (pullback.fst a (m i)))
  have hs : (⨅ i : σ, (O'.f i ≫ b₀).ker) = b₀.ker :=
    b₀.iInf_ker_openCover_map_comp O'
  simpa only [hk] using hs.trans (Scheme.Hom.ker_eq_bot b₀)

end
end BiranII.FiniteSchematicUnionFlat
