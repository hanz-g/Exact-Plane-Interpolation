import EPINativeSectionNaturality
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.Abel

/-! The degree-one pushforward bridge uses ordinary sheaf sections here.
This file assumes no derived identification or acyclicity. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace BiranII.NativeTwoOpenSectionLift
universe u
set_option autoImplicit false
variable {X : Scheme.{u}}

/-- Evaluating a mono-exact row on any actual open is exact at its middle.
The quotient need not be quasicoherent. -/
theorem native_sections_exact_of_mono_exact (S : ShortComplex X.Modules)
    (hS : S.Exact) [Mono S.f] (W : X.Opens) :
    Function.Exact (S.f.app W) (S.g.app W) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (op W)
  let _ : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op W)))
  let _ : T.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have hE : (S.map T).Exact :=
    hS.map_of_mono_of_preservesKernel T inferInstance inferInstance
  intro y
  constructor
  · intro hy
    exact (ShortComplex.moduleCat_exact_iff (S.map T)).mp hE y hy
  · rintro ⟨x, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, S.zero,
      Scheme.Modules.Hom.zero_app]
    rfl

/-- Local lifts of a section on the two true opens glue when the corresponding
kernel restriction-difference is onto. -/
theorem native_sections_lift_of_two_open_difference
    {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C) (hz : f ≫ g = 0)
    (U V W : X.Opens) (i : U ⟶ W) (j : V ⟶ W) (hCov : W ≤ U ⊔ V)
    (hl : Function.Surjective (g.app U)) (hr : Function.Surjective (g.app V))
    (hex : Function.Exact (f.app (U ⊓ V)) (g.app (U ⊓ V)))
    (hd : Function.Surjective (fun p : Γ(A,U) × Γ(A,V) =>
      A.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p.1 -
      A.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op p.2)) :
    Function.Surjective (g.app W) := by
  intro s
  obtain ⟨a,ha⟩ := hl (C.presheaf.map i.op s)
  obtain ⟨b,hb⟩ := hr (C.presheaf.map j.op s)
  let l : U ⊓ V ⟶ U := homOfLE inf_le_left
  let r : U ⊓ V ⟶ V := homOfLE inf_le_right
  have h0 : g.app (U ⊓ V) (B.presheaf.map l.op a - B.presheaf.map r.op b) = 0 := by
    rw [map_sub, EPI.NativeSectionNaturality.app_restrict g l a, EPI.NativeSectionNaturality.app_restrict g r b, ha, hb, EPI.NativeSectionNaturality.restrict_comp C l i s, EPI.NativeSectionNaturality.restrict_comp C r j s]
    have h : l ≫ i = r ≫ j := Subsingleton.elim _ _
    rw [h, sub_self]
  obtain ⟨t,ht⟩ := (hex _).mp h0
  obtain ⟨⟨c,d⟩,hcd⟩ := hd t
  change A.presheaf.map l.op c - A.presheaf.map r.op d = t at hcd
  let a' : Γ(B,U) := a - f.app U c
  let b' : Γ(B,V) := b - f.app V d
  have hcomp : B.presheaf.map l.op a' = B.presheaf.map r.op b' := by
    have he : f.app (U ⊓ V) (A.presheaf.map l.op c) -
        f.app (U ⊓ V) (A.presheaf.map r.op d) =
        B.presheaf.map l.op a - B.presheaf.map r.op b := by
      rw [← map_sub, hcd, ht]
    apply sub_eq_zero.mp
    dsimp only [a',b']
    rw [map_sub, map_sub, ← EPI.NativeSectionNaturality.app_restrict f l c, ← EPI.NativeSectionNaturality.app_restrict f r d]
    calc
      _ = (B.presheaf.map l.op a - B.presheaf.map r.op b) -
          (f.app (U ⊓ V) (A.presheaf.map l.op c) -
           f.app (U ⊓ V) (A.presheaf.map r.op d)) := by abel
      _ = 0 := sub_eq_zero.mpr he.symm
  have zero (E : X.Opens) (x : Γ(A,E)) : g.app E (f.app E x) = 0 := by
    have h := ConcreteCategory.congr_hom (congrArg (fun m : A ⟶ C => m.app E) hz) x
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app] at h
    exact h
  have ha' : g.app U a' = C.presheaf.map i.op s := by
    dsimp only [a']
    rw [map_sub, zero, sub_zero,ha]
  have hb' : g.app V b' = C.presheaf.map j.op s := by
    dsimp only [b']
    rw [map_sub, zero, sub_zero,hb]
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨B.presheaf,B.isSheaf⟩
  let D : Bool → X.Opens := fun q => if q then U else V
  let k : ∀ q : Bool, D q ⟶ W := fun q => match q with
    | false => j
    | true => i
  let x : ∀ q : Bool, Γ(B,D q) := fun q => match q with
    | false => b'
    | true => a'
  have hD : W ≤ ⨆ q : Bool, D q := hCov.trans
    (sup_le (le_iSup D true) (le_iSup D false))
  have hx : TopCat.Presheaf.IsCompatible B.presheaf D x := by
    intro s t
    cases s <;> cases t
    · rfl
    · have hOpp : V ⊓ U = U ⊓ V := inf_comm _ _
      let v : V ⊓ U ⟶ U ⊓ V := eqToHom hOpp
      change B.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op b' =
        B.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a'
      exact (EPI.NativeSectionNaturality.restrict_comp B v r b').symm.trans
        ((congrArg (fun z => B.presheaf.map v.op z) hcomp.symm).trans
          (EPI.NativeSectionNaturality.restrict_comp B v l a'))
    · exact hcomp
    · rfl
  obtain ⟨y,hy,_⟩ : ∃! y : Γ(B,W), ∀ q : Bool, B.presheaf.map (k q).op y = x q :=
    F.existsUnique_gluing' D W k hD x hx
  refine ⟨y,?_⟩
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨C.presheaf,C.isSheaf⟩
  exact G.eq_of_locally_eq₂ i j hCov _ _
    ((EPI.NativeSectionNaturality.app_restrict g i y).symm.trans ((congrArg (fun z => g.app U z) (hy true)).trans ha'))
    ((EPI.NativeSectionNaturality.app_restrict g j y).symm.trans ((congrArg (fun z => g.app V z) (hy false)).trans hb'))

end BiranII.NativeTwoOpenSectionLift
