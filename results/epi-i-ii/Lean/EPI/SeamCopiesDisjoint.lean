import EPI.SeamLineSchemeResult

/-! Finitely many copies of the base scheme with disjoint sections and a projection. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
abbrev family (n : ℕ) (X : Scheme.{u}) (_ : Fin n) := X

abbrev total (n : ℕ) (X : Scheme.{u}) := ∐ family n X

abbrev sectionOf (X : Scheme.{u}) (i : Fin n) : X ⟶ total n X :=
  Sigma.ι (family n X) i

def forget (n : ℕ) (X : Scheme.{u}) : total n X ⟶ X :=
  Sigma.desc (f:=family n X) (fun _ => 𝟙 X)

theorem on_copy (i : Fin n) : sectionOf X i ≫ forget n X = 𝟙 X :=
  Sigma.ι_comp_desc _ _

theorem cover (z : total n X) : ∃ i : Fin n, ∃ x : X, sectionOf X i x = z := by
  let c := sigmaOpenCover (family n X)
  exact ⟨c.idx z,c.covers z⟩

theorem at_copy (i : Fin n) (x : X) : forget n X (sectionOf X i x) = x := by
  rw [← Scheme.Hom.comp_apply,on_copy]
  rfl

theorem index_unique (i j : Fin n) (x y : X) (h : sectionOf X i x = sectionOf X j y) : i = j :=
  congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp h)

theorem disjoint (X : Scheme.{u}) {i j : Fin n} (h : i ≠ j) :
    Disjoint (sectionOf X i).opensRange (sectionOf X j).opensRange :=
  disjoint_opensRange_sigmaι _ _ _ h

end
end EPI.Incidence.Coble.Copies
