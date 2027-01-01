import EPIPaperITwoAxes

/-! Detecting the entire marked set intrinsically, including all non-closed points in the complement. -/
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

variable [IsAlgClosed K]

theorem OrdinaryStalk.singular {R : Type u} [CommRing R] (h : OrdinaryStalk K R) :
    ¬ IsDomain R := by
  obtain ⟨e⟩ := h.standard
  intro h
  exact not_domain K (Function.Injective.isDomain e.symm e.symm.injective)

def crossingsOf (Y : Scheme.{u}) := {y : Y // ¬ IsDomain (Y.presheaf.stalk y)}

theorem LocalForm.detect (s : LocalForm K I J) (y : I.subscheme) :
    (¬ IsDomain (I.subscheme.presheaf.stalk y)) ↔ I.subschemeι y ∈ J.support := by
  exact ⟨fun n => Classical.byContradiction fun h => n (s.away y h).domain,
    fun h => (s.at_point y h).2.singular⟩

def LocalForm.points (s : LocalForm K I J) : crossingsOf I.subscheme ≃ ↥J.support :=
  (Equiv.subtypeEquivRight s.detect).trans (read_points s.subset)

theorem LocalForm.ordinary (s : LocalForm K I J) (y : crossingsOf I.subscheme) :
    IsClosed {y.val} ∧ Nonempty (↑(I.subscheme.presheaf.stalk y.val) ≃+* Node K) := by
  obtain ⟨c,u⟩ := s.at_point y.val ((s.detect y.val).mp y.property)
  exact ⟨c,u.standard⟩

end
end EPI.Incidence.Coble.TwoBranches
