import EPIOpenTestZero

/-! A chart presenting the comapped ideal by any closed immersion suffices. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y Z : Scheme.{u}}
open Scheme.IdealSheafData

theorem misses (I : X.IdealSheafData) (l : Y ⟶ X) [IsOpenImmersion l]
    (h : I.comap l = 1) (x : I.subscheme) : I.subschemeι x ∉ Set.range l := by
  intro hx
  have e : x ∈ (Limits.pullback.fst I.subschemeι l).opensRange := by
    rw [Scheme.Hom.opensRange_pullbackFst]
    exact hx
  obtain ⟨z,_⟩ := (show x ∈ Set.range (Limits.pullback.fst I.subschemeι l) from e)
  have u := over_ideal I l
  rw [h,one_eq_top,top_le_iff,Scheme.Hom.ker_eq_top_iff_isEmpty] at u
  exact isEmptyElim z

theorem closed_tests (I : X.IdealSheafData) (M : X.Modules) (s : Γ(M,⊤))
    (h : ∀ x : I.subscheme, ∃ (V T : Scheme.{u}) (l : V ⟶ X) (q : T ⟶ V),
      IsOpenImmersion l ∧ I.subschemeι x ∈ Set.range l ∧ IsClosedImmersion q ∧
      q.ker ≤ I.comap l ∧ (q ≫ l).pullbackSections M ⊤ s = 0) :
    I.subschemeι.pullbackSections M ⊤ s = 0 := by
  apply open_zero ((pullback I.subschemeι).obj M)
  intro x
  obtain ⟨V,T,l,q,hl,hx,hq,hk,hs⟩ := h x
  let p := Limits.pullback.fst I.subschemeι l
  let b := Limits.pullback.snd I.subschemeι l
  refine ⟨_,p,inferInstance,?_,?_⟩
  · change x ∈ (Limits.pullback.fst I.subschemeι l).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst]
    exact hx
  have a := hk.trans (over_ideal I l)
  let r := IsClosedImmersion.lift q b a
  have hr : r ≫ (q ≫ l) = p ≫ I.subschemeι := by
    rw [← Category.assoc,IsClosedImmersion.lift_fac q b a]
    exact (Limits.pullback.condition (f:=I.subschemeι) (g:=l)).symm
  apply (comp_zero p I.subschemeι rfl M s).mpr
  apply (comp_zero r (q ≫ l) hr M s).mp
  rw [hs]
  exact (r.pullbackSections _ ⊤).map_zero

end
end EPI.Incidence.Coble.Hartogs
