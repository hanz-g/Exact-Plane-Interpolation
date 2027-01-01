import EPIPaperITwoLocalPiece

/-! Transport local component charts, retaining closedness of points in both directions. -/
namespace EPI.Incidence.Coble.TwoBranches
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
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

variable {A B : Type u} [CommRing A] [CommRing B]

theorem Model.of_eq (e : J.stalkIdeal x = I.stalkIdeal x) (h : Model I x A) :
    Model J x A := by
  unfold Model at *
  rwa [e]

theorem Pieces.change (s : Pieces I Y) (e : Z ≅ Y) : Pieces I Z := by
  intro x h
  obtain ⟨f,y,c,rfl,t⟩ := s x h
  refine ⟨e.hom ≫ f,e.inv y,inferInstance,?_,?_⟩
  · rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e.inv, e.inv_hom_id]
    rfl
  rw [t,Scheme.Hom.ker_comp_of_isIso]

theorem Pieces.stalk (s : Pieces I Y) (hx : x ∈ I.support) :
    ∃ y : Y, (IsClosed {x} → IsClosed {y}) ∧ Model I x (Y.presheaf.stalk y) := by
  obtain ⟨f,y,c,rfl,t⟩ := s x hx
  refine ⟨y,fun h => ?_,Model.of_eq t (branch f y)⟩
  have a := h.preimage f.continuous
  have eq : f ⁻¹' {f y} = {y} := Set.ext fun _ => f.injective.eq_iff
  rwa [eq] at a

theorem Pieces.rational (s : Pieces I (SpecOf K)) (hx : x ∈ I.support) :
    IsClosed {x} ∧ Model I x K := by
  obtain ⟨f,y,c,rfl,t⟩ := s x hx
  refine ⟨?_,Model.of_eq t (field_point f (Set.mem_range_self y))⟩
  have d : Set.range f = {f y} := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      exact congrArg f (Subsingleton.elim z y)
    intro h
    exact ⟨y,(show w = f y from h).symm⟩
  exact d ▸ f.isClosedEmbedding.isClosed_range

end
end EPI.Incidence.Coble.TwoBranches
