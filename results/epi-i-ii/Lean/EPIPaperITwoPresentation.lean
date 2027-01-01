import EPIPaperITwoPatchEquiv

/-! A branch through a point as a quotient map of the ambient local ring. -/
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

def Model (I : X.IdealSheafData) (x : X) (A : Type u) [CommRing A] : Prop :=
  Nonempty ((X.presheaf.stalk x ⧸ I.stalkIdeal x) ≃+* A)

variable {A B : Type u} [CommRing A] [CommRing B]

theorem Model.trans (c : Model I x A) (e : A ≃+* B) : Model I x B :=
  c.elim fun h => ⟨h.trans e⟩

theorem branch (f : Y ⟶ X) [IsClosedImmersion f] (y : Y) :
    Model f.ker (f y) (Y.presheaf.stalk y) := by
  have h : Function.Surjective (f.stalkMap y).hom := f.stalkMap_surjective y
  exact ⟨(Ideal.quotEquivOfEq (f.ker_stalkMap_of_isClosedImmersion y).symm).trans
    (RingHom.quotientKerEquivOfSurjective h)⟩

theorem Model.channel (c : Model I x A) :
    ∃ p : X.presheaf.stalk x →+* A, Function.Surjective p ∧ p.ker = I.stalkIdeal x := by
  obtain ⟨h⟩ := c
  refine ⟨h.toRingHom.comp (Ideal.Quotient.mk _),
    h.surjective.comp Ideal.Quotient.mk_surjective,?_⟩
  ext z
  rw [RingHom.mem_ker,RingHom.comp_apply]
  change h (Ideal.Quotient.mk _ z) = 0 ↔ _
  rw [map_eq_zero_iff _ h.injective,Ideal.Quotient.eq_zero_iff_mem]

end
end EPI.Incidence.Coble.TwoBranches
