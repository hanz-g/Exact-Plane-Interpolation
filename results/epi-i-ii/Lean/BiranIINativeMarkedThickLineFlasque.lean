import BiranIINativeClosedLineDiagram
import BiranIINativeMarkedThickeningOpen
import Mathlib.Topology.Sheaves.Flasque

/-! A genuine thick rational closed mark has subsingleton underlying
space, including the zero power (empty scheme). Its actual pulled
line is flasque on that space; direct image preserves flasqueness.
No length, coordinate chart, or positive multiplicity premise. -/
namespace BiranII.NativeMarkedThickLineFlasque
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_marked_thick_line_isFlasque
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion p]
    (w : ℕ) (D₀ : Y.Modules) :
    (nativePushPullLine (p.ker ^ w).subschemeι D₀).presheaf.IsFlasque := by
  classical
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let K := p.ker ^ w
  let f := K.subschemeι
  have hRange : Set.range f ⊆ Set.range p := by
    change Set.range K.subschemeι ⊆ Set.range p
    rw [K.range_subschemeι]
    change ((p.ker ^ w).support : Set Y) ⊆ Set.range p
    cases w with
    | zero =>
      rw [pow_zero]
      change (((⊤ : Y.IdealSheafData).support : Set Y)) ⊆ Set.range p
      rw [Scheme.IdealSheafData.support_top]
      exact Set.empty_subset _
    | succ w =>
      simpa only [support_pow_succ, Scheme.Hom.support_ker,
        p.isClosedEmbedding.isClosed_range.closure_eq] using
        (Set.Subset.rfl : Set.range p ⊆ Set.range p)
  have hSub : Subsingleton K.subscheme := by
    constructor
    intro x y
    apply f.isClosedEmbedding.injective
    obtain ⟨a,ha⟩ := hRange ⟨x,rfl⟩
    obtain ⟨b,hb⟩ := hRange ⟨y,rfl⟩
    exact ha.symm.trans ((congrArg (fun z : Spec (CommRingCat.of k) => p z)
      (Subsingleton.elim a b)).trans hb)
  let F := (Scheme.Modules.pullback f).obj D₀
  have hF : F.presheaf.IsFlasque := by
    constructor
    intro U V i
    rw [AddCommGrpCat.epi_iff_surjective]
    by_cases hV : (V.unop : Set K.subscheme).Nonempty
    · obtain ⟨x,hx⟩ := hV
      have hle : U.unop ≤ V.unop := by
        intro z _
        exact (hSub.elim x z) ▸ hx
      have hUV : U = V := congrArg Opposite.op (le_antisymm hle (leOfHom i.unop))
      subst V
      have hi : i = 𝟙 U := Subsingleton.elim _ _
      have hm : F.presheaf.map i = 𝟙 (F.presheaf.obj U) :=
        (congrArg (fun a : U ⟶ U => F.presheaf.map a) hi).trans (F.presheaf.map_id U)
      intro z
      exact ⟨z,(congrArg (fun m : F.presheaf.obj U ⟶ F.presheaf.obj U => m z) hm).trans
        (AddCommGrpCat.id_apply _ _)⟩
    · intro z
      refine ⟨0,?_⟩
      apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
      intro x hx
      exact False.elim (hV ⟨x,hx⟩)
  let _ : F.presheaf.IsFlasque := hF
  exact TopCat.Presheaf.IsFlasque.pushforward_isFlasque F.presheaf f.base

end
end BiranII.NativeMarkedThickLineFlasque
