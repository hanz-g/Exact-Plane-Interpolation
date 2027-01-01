import EPI.SeamCopiesWeights

/-! The base projection and one weight coordinate distinguish maps from any scheme, including nonreduced and disconnected tests. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {K : Type u} [Field K] (f : Z ⟶ SpecOf K) (r : Fin n → K)
theorem recover (a : X ⟶ total n Z) (i : Fin n) (h : Set.range a ⊆ Set.range (sectionOf Z i)) :
    a ≫ forget n Z ≫ sectionOf Z i = a := by
  have t := IsOpenImmersion.lift_fac (sectionOf Z i) a h
  calc
    _ = (IsOpenImmersion.lift (sectionOf Z i) a h ≫ sectionOf Z i) ≫ forget n Z ≫
          sectionOf Z i := by rw [t]
    _ = _ := by rw [Category.assoc,← Category.assoc (sectionOf Z i),on_copy,
      Category.id_comp,t]

theorem separates (d : Function.Injective r) (a b : X ⟶ total n Z)
    (q : a ≫ forget n Z = b ≫ forget n Z) (t : a ≫ weight f r = b ≫ weight f r) :
    a = b := by
  apply Scheme.Cover.hom_ext ((sigmaOpenCover (family n Z)).pullback₁ a)
  intro i
  let j : Fin n := i
  let u := pullback.fst a (sectionOf Z j)
  change u ≫ a = u ≫ b
  have m : Set.range (u ≫ a) ⊆ Set.range (sectionOf Z j) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨pullback.snd a (sectionOf Z j) x,by
      rw [← Scheme.Hom.comp_apply,← pullback.condition]⟩
  have l : Set.range (u ≫ b) ⊆ Set.range (sectionOf Z j) := by
    rintro _ ⟨x,rfl⟩
    apply label_of_weight f r d ((u ≫ a) x) _ _ _ (m (Set.mem_range_self _))
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,Category.assoc,Category.assoc,t]
  rw [← recover (u ≫ a) j m,← recover (u ≫ b) j l,← Category.assoc (u ≫ a),
    ← Category.assoc (u ≫ b),Category.assoc u a,Category.assoc u b,q]

end
end EPI.Incidence.Coble.Copies
