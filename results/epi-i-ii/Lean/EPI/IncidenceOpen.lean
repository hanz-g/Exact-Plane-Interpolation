import EPI.IncidenceGlobal

/-! Explicit nonvanishing tests on the marked sextic. No variable in a denominator occurs in these residue checks. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

/-- The open test at the original residue point. -/
def good (u : E) : Bool :=
  !((QuadraticAlgebra.norm (Term.atPoint start u)).val == 0)

theorem good_unit {u : E} (h : good u) : IsUnit (Term.atPoint solution u) := by
  rw [unit_iff,Term.map,residue]
  intro e
  simp [good,e] at h

variable {K : Type*} [Field K]

theorem persists (e : FieldOfDefinition →+* K) {u : E} (h : good u) :
    Term.atPoint (point e) u ≠ 0 := by
  rw [point,← Term.map]
  apply (map_ne_zero_iff e e.injective).mpr
  apply (map_ne_zero_iff loc loc.injective).mp
  rw [Term.map,loc_model,localPoint,← Term.map]
  exact ((good_unit h).map realize).ne_zero

def derivX (a : E) : E :=
  v 1 + a*(2*v 2 + a*(3*v 3 + a*(a*(6*a))))
def derivY (a : E) : E :=
  16 + a*(16*v 7 + a*(12*v 6 + a*(8*v 5 + a*(5*v 4))))
def derivZ (a : E) : E :=
  1 + a*(2*v 8 + a*(3*v 9 + a*(4*v 10)))

def tangent (a b : E) :=
  X a * (derivY a * derivZ b - derivZ a * derivY b)
    - Y a * (derivX a * derivZ b - derivZ a * derivX b)
    + Z a * (derivX a * derivY b - derivY a * derivX b)

def lineWedge (a b : E) := X a * Z b - X b * Z a

def anchor (i : Fin 4) := t (i.castAdd 18)
def left (i : Fin 9) := t (node i).1
def right (i : Fin 9) := t (node i).2

structure Open (x : Point K) : Prop where
  base : Term.atPoint x (v 0) ≠ 0
  top : Term.atPoint x (v 4) ≠ 0
  nonzero : ∀ i, contact x i ≠ 0
  unramified : ∀ i, contact x i * contact x i - 2 ≠ 0
  distinct : Function.Injective (contact x)
  line : ∀ i, Term.atPoint x (Z (anchor i)) ≠ 0
  simple : ∀ i, Term.atPoint x (derivY (anchor i)) ≠ 0
  residual : ∀ i j, i ≠ j → Term.atPoint x (lineWedge (anchor i) (anchor j)) ≠ 0
  chart : ∀ i, Term.atPoint x (Y (left i)) ≠ 0 ∧ Term.atPoint x (Y (right i)) ≠ 0
  separate : ∀ i j, i ≠ j → Term.atPoint x (det X (left i) (left j)) ≠ 0
  transverse : ∀ i, Term.atPoint x (tangent (left i) (right i)) ≠ 0

theorem unary {n : ℕ} [NeZero n] (e : FieldOfDefinition →+* K) (u : Fin n → E)
    (h : allFin fun i => good (u i)) (i) : Term.atPoint (point e) (u i) ≠ 0 :=
  persists e (all_ok h i)

theorem binary {n : ℕ} [NeZero n] (e : FieldOfDefinition →+* K)
    (u : Fin n → Fin n → E) (h : allFin fun i => allFin fun j =>
      decide (i=j) || good (u i j)) (i j) (a : i ≠ j) :
    Term.atPoint (point e) (u i j) ≠ 0 := by
  apply persists
  have d := all_ok (all_ok h i) j
  simpa only [a,decide_false,Bool.false_or] using d

end Marked

end
end EPI.Incidence
