import EPIPaperIRulingDescent

/-! The label fixes a unique section on any reduced finite-type overlap over the center. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

theorem Sections.restrict (a : Sections J I b f) (g : Y ⟶ X) :
    Sections J I (g ≫ b) (fun j => g ≫ f j) := by
  refine ⟨fun j => by rw [Category.assoc,a.above],fun j =>
    (a.inside j).trans (Scheme.Hom.le_ker_comp _ _),?_⟩
  intro R _ _ y z h u
  rw [← Category.assoc] at h
  simpa only [Category.assoc] using a.fibers (y ≫ g) z h u

theorem Certified.restrict (a : Certified I t b φ f) (g : Y ⟶ X) :
    Certified I t (g ≫ b) (g ≫ φ) (fun j => g ≫ f j) := by
  refine ⟨a.toSections.restrict g,?_⟩
  intro y h j
  rw [← Category.assoc] at h
  simpa only [Category.assoc] using a.label (y ≫ g) h j

theorem Certified.unique [IsAlgClosed K] [AlgebraicGeometry.IsReduced X]
    [LocallyOfFiniteType φ] [IsSeparated J.blowupToBase]
    {g : Fin n → (X ⟶ J.blowup)} (a : Certified I t b φ f)
    (u : Unambiguous t) (d : Certified I t b φ g) (j : Fin n) : f j = g j := by
  apply ext_over φ J.blowupToBase ((a.above j).trans (d.above j).symm)
  intro x h
  exact d.pick u h (by rw [Category.assoc,a.above])
    ((a.inside j).trans (Scheme.Hom.le_ker_comp _ _)) (a.label x h j)

end
end EPI.Incidence.Coble.RulingPoint
