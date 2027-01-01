import EPI.SlowContactsEdges

/-! Each normal line cuts out one reduced point, given throughout by the same projective expression. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

open FastCurve
variable {s : Bin (Geometric K)} {b₀ b₁ : Bool} {i' : Fin 2}

variable {old moved : Ten → L × L} {j' q' s' : Bin L} {c h : L} {Z : Fin 2 → L}

variable {O : Ten → Geometric K × Geometric K} {U : Fin 2 → Geometric K}
variable {J' Q' : Bin (Geometric K)} {c' : Geometric K}

variable {D : Atlas T s}
def live (L₀ : Expansion K 1) (z : Fin 2 → K) :=
  eval z (layers L₀ 0) ≠ 0 ∨ eval z (layers L₀ 1) ≠ 0

def poleVector (L₀ : Expansion K 1) (z : Fin 2 → K) : Fin 2 → K :=
  ![-eval z (layers L₀ 1),eval z (layers L₀ 0)]

theorem degree_one (a b : K) (L₀ : Expansion K 1) (z : Fin 2 → K) :
    atPair a b (fiberAt z (layers L₀)) =
      eval z (layers L₀ 0)*a + eval z (layers L₀ 1)*b := by
  rw [fiberAt,eval_poly,Fin.sum_univ_two]
  simp

theorem ratio (u : Fin 2 → K) (L₀ : Expansion K 1) (z : Fin 2 → K) :
    atPair (u 0) (u 1) (fiberAt z (layers L₀)) = 0 ↔ Parallel u (poleVector L₀ z) := by
  rw [degree_one]
  constructor
  · intro d i j
    fin_cases i <;> fin_cases j
    · rfl
    · change u 0 * eval z (layers L₀ 0) = u 1 * -eval z (layers L₀ 1)
      rw [mul_neg,mul_comm,mul_comm (u 1)]
      exact eq_neg_of_add_eq_zero_left d
    · change u 1 * -eval z (layers L₀ 1) = u 0 * eval z (layers L₀ 0)
      rw [mul_neg,mul_comm,mul_comm (u 0)]
      exact (eq_neg_of_add_eq_zero_left d).symm
    rfl
  intro h
  have d : u 0 * eval z (layers L₀ 0) = u 1 * -eval z (layers L₀ 1) := h 0 1
  rw [mul_comm _ (u 0),mul_comm _ (u 1),d,mul_neg,neg_add_cancel]

theorem live.reduced (h : live L₀ z) :
    poleVector L₀ z ≠ 0 ∧ SimpleFinite (fiberAt z (layers L₀)) := by
  constructor
  · intro g
    have a : -eval z (layers L₀ 1) = 0 := congrFun g 0
    exact h.elim (fun v => v (congrFun g 1)) (fun v => v (neg_eq_zero.mp a))
  intro t r
  rw [degree_one,mul_one] at r
  rw [fiberAt,binary_prime,Fin.sum_univ_two]
  have k : eval z (layers L₀ 0) ≠ 0 := by
    intro u
    rw [u,zero_mul,zero_add] at r
    exact (h.resolve_left (not_not.mpr u)) r
  simpa using k

end
end EPI.Incidence.Coble.SlowContacts
