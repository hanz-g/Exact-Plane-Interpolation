import EPIPaperIEulerTwoLines

/-! A finite cohomology calculation with an explicit vanishing range. -/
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

structure Value (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (M : X.Modules) (d : ℕ) (a : ℤ) : Prop where
  finite : ∀ i : ℕ, Module.Finite K (Cohomology M i)
  vanish : ∀ i : ℕ, d ≤ i → Subsingleton (Cohomology M i)
  euler : eulerCharBelow K X M 2 = a

theorem Value.sum (m : Value K M d a) (n : Value K N d b) :
    Value K (M ⊞ N) d (a+b) := by
  have := m.finite
  have := n.finite
  constructor
  · intro i
    exact Module.Finite.equiv (cohomologyBiprodLinearEquiv K M N i).symm
  · intro i h
    have := m.vanish i h
    have := n.vanish i h
    exact (cohomologyBiprodLinearEquiv K M N i).injective.subsingleton
  · rw [eulerCharBelow_biprod K M N 2 (fun i _ => m.finite i) (fun i _ => n.finite i),
      m.euler,n.euler]

theorem Value.weaken {e : ℕ} (m : Value K M d a) (h : d ≤ e) : Value K M e a :=
  ⟨m.finite,fun i hi => m.vanish i (h.trans hi),m.euler⟩

end
end EPI.Incidence.Coble.CurveEuler
