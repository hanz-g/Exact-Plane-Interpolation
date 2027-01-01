import EPIPaperIEulerMayer

/-! Transport the calculation along over-isomorphisms and closed inclusions, in every degree. -/
namespace EPI.Incidence.Coble.CurveEuler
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
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open CategoryTheory CategoryTheory.Limits
variable [X.Over (Spec (.of K))]
variable {M N : X.Modules} {a b c : ℤ} {d : ℕ}

abbrev O (X : Scheme.{u}) := (InvertibleSheaf.trivial X).obj

theorem Value.change [Y.Over (Spec (.of K))] {L : Y.Modules} (m : Value K M d a)
    (e : ∀ i, Cohomology M i ≃ₗ[K] Cohomology L i) : Value K L d a := by
  constructor
  · intro i
    have := m.finite i
    exact Module.Finite.equiv (e i)
  · intro i h
    have := m.vanish i h
    exact (e i).symm.injective.subsingleton
  · rw [eulerCharBelow_two, ← (e 0).finrank_eq,← (e 1).finrank_eq,← eulerCharBelow_two]
    exact m.euler

theorem Value.move [Y.Over (Spec (.of K))] (m : Value K (O X) d a)
    (g : X ⟶ Y) [IsIso g] (h : g ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K)) :
    Value K (O Y) d a := by
  have : g.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr h
  exact m.change (g.cohomologyTrivialBaseLinearEquivOfIsIso K)

theorem on_subscheme (I : X.IdealSheafData) :
    Value K I.pushforwardSubscheme d a ↔ Value K (O I.subscheme) d a := by
  let e (i : ℕ) := (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
    (SheafOfModules.unit I.subscheme.ringCatSheaf) i).trans
    (trivialCohomologyBaseLinearEquiv K I.subscheme i).symm
  exact ⟨fun v => v.change e, fun v => v.change (fun i => (e i).symm)⟩

end
end EPI.Incidence.Coble.CurveEuler
