import EPIPaperICommonThicknessLabelledFibre

/-! I, §7.1. Read each oriented loop from the original exhaustive list of 22 labels. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Index an ordered cycle by its number of internal components. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.FastCurve

/-- One oriented loop in the existing graph, indexed by its internal count. -/
structure Route (n : ℕ) where
  pos : 0 < n
  v : ℕ → Vertex
  label : ℕ → Label
  start : v 0 = lineV
  finish : v (n+1) = lineV
  internal : ∀ i, 0 < i → i ≤ n → v i ≠ lineV
  joins_next : ∀ i, i ≤ n → joins (label i) (v i) (v (i+1))
  separate : ∀ i, i < n → label i ≠ label (i+1)
  only : ∀ i, i < n → ∀ {α m}, joins α (v (i+1)) m →
    α = label i ∨ α = label (i+1)

theorem endpoint {α : Label} {v w x y : Vertex} (h : joins α v w) (k : joins α x y) :
    v = x ∨ v = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases k with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f]

open scoped Fin.CommRing in
def around {n : ℕ} (pos : 0 < n) (v : Fin (n+1) → Vertex) (p : Fin (n+1) → Label)
    (root : v 0 = lineV) (vi : Function.Injective v) (pi : Function.Injective p)
    (next : ∀ i, joins (p i) (v i) (v (i+1)))
    (all : ∀ {i α x}, i ≠ 0 → joins α (v i) x → ∃ j, α = p j) : Route n where
  pos := pos
  v i := v (Nat.cast i)
  label i := p (Nat.cast i)
  start := by simpa using root
  finish := by simpa using root
  internal i h hi := by
    rw [← root]
    exact vi.ne (Fin.ne_of_val_ne (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)];simp [h.ne']))
  joins_next i _ := by rw [Nat.cast_add,Nat.cast_one];exact next _
  separate i h := pi.ne (Fin.ne_of_val_ne (by
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega))
  only i h α m e := by
    have nz : (Nat.cast (i+1) : Fin (n+1)) ≠ 0 := Fin.ne_of_val_ne (by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      simp)
    obtain ⟨j,rfl⟩ := all nz e
    rcases endpoint e (next j) with u|u
    · exact Or.inr (congrArg p (vi u).symm)
    have a := vi u
    rw [Nat.cast_add,Nat.cast_one] at a
    exact Or.inl (congrArg p (add_right_cancel a).symm)
end

section
/-! I, §7.1. The existing list of all 22 labels rules out any other attachment to an interior vertex. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.FastCurve

def longRoute : Route 15 :=
  around (by decide) longVertices longWalk rfl vertices_simple.1
    (fun _ _ e => Sum.inl.inj (walks.2.2.1.injective
      (show visits (.inl _) = visits (.inl _) from e))) consecutive.1 (by
      intro i α x n u
      obtain ⟨j,rfl⟩ := walks.2.2.1.surjective α
      cases j with
      | inl j => exact ⟨j,rfl⟩
      | inr j =>
        rcases endpoint u (consecutive.2 j) with e|e <;>
          exact (n ((vertices_simple.2.2 _ _).mp e).1).elim)

def shortRoute : Route 5 :=
  around (by decide) shortVertices shortWalk rfl vertices_simple.2.1
    (fun _ _ e => Sum.inr.inj (walks.2.2.1.injective
      (show visits (.inr _) = visits (.inr _) from e))) consecutive.2 (by
      intro i α x n u
      obtain ⟨j,rfl⟩ := walks.2.2.1.surjective α
      cases j with
      | inr j => exact ⟨j,rfl⟩
      | inl j =>
        rcases endpoint u (consecutive.1 j) with e|e <;>
          exact (n ((vertices_simple.2.2 _ _).mp e.symm).2).elim)

theorem route_ends :
    longRoute.label 0 = longWalk 0 ∧ longRoute.label 15 = longWalk 15 ∧
    shortRoute.label 0 = shortWalk 0 ∧ shortRoute.label 5 = shortWalk 5 :=
  ⟨rfl,rfl,rfl,rfl⟩
end

end
end EPI.FastChain.Thickness
