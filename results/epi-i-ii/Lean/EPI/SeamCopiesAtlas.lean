import EPI.SeamCopiesPatch

/-! Gluing a family of actual split equations along the common labelled overlaps. -/
namespace EPI.Incidence.Coble.Copies
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme
variable {X Y Z : Scheme.{u}} {n : ℕ}
variable {J : Type u} {p : J → Patch n Z}
def Covers (p : J → Patch n Z) : Prop :=
  ∀ z : Z, ∃ j : J, ∃ x, (p j).toBase x = z

theorem upstairs (h : Covers p) (z : total n Z) :
    ∃ j : J, ∃ x, arrow (p j) x = z := by
  obtain ⟨j,t⟩ := h (forget n Z z)
  exact ⟨j,(above_range _ _).mpr t⟩

def atlas (h : Covers p) : (total n Z).OpenCover.{u} :=
  Scheme.Cover.mkOfCovers J (fun j => SpecOf (p j).B) (fun j => arrow (p j))
    (upstairs h) (fun _ => inferInstance)

abbrev glued (h : Covers p) := (atlas h).gluedCover.glued

def iso (h : Covers p) : glued h ≅ total n Z := asIso (atlas h).fromGlued

def inclusion (h : Covers p) (j : J) : SpecOf (p j).B ⟶ glued h := (atlas h).gluedCover.ι j

instance inclusion_open (h : Covers p) (j : J) : IsOpenImmersion (inclusion h j) :=
  (atlas h).gluedCover.ι_isOpenImmersion j

theorem inclusion_iso (h : Covers p) (j : J) : inclusion h j ≫ (iso h).hom = arrow (p j) :=
  (atlas h).ι_fromGlued j

theorem jointly (h : Covers p) (x : glued h) : ∃ j : J, ∃ z, inclusion h j z = x :=
  (atlas h).gluedCover.ι_jointly_surjective x

end
end EPI.Incidence.Coble.Copies
