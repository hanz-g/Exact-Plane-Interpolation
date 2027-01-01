import EPI.RotationNominal

/-! The same integer pole bounds persist in a two-dimensional one-sided neighborhood of the nominal slopes, even at ties. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open Filter Topology

/-- The one-sided floor of x+u*y as u tends to zero through positive reals. -/
def wall (x y : ℝ) := if y < 0 then -⌊-x⌋-1 else ⌊x⌋

theorem right_wall (x : ℝ) {y : ℝ} (p : 0 < y) :
    ∀ᶠ u : ℝ in 𝓝 0, 0 < u → Strict (x+u*y) ⌊x⌋ := by
  have h : ContinuousAt (fun u : ℝ => x+u*y) 0 := by fun_prop
  have t := (tendsto_order.mp h.tendsto).2 ((⌊x⌋:ℝ)+1) (by simp)
  filter_upwards [t] with u a b
  exact ⟨(Int.floor_le x).trans_lt (lt_add_of_pos_right _ (mul_pos b p)),a⟩

theorem strict_wall (x : ℝ) {y : ℝ} (w : y ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝 0, 0 < u → Strict (x+u*y) (wall x y) := by
  rcases w.lt_or_gt with h|h
  · rw [wall,ite_eq_left h]
    filter_upwards [right_wall (-x) (neg_pos.mpr h)] with u a b
    have p := a b
    unfold Strict
    push_cast
    constructor <;> linarith only [p.1,p.2]
  rw [wall,ite_eq_right h.not_gt]
  exact right_wall x h

namespace Problem

variable {r : Problem} {t : ℝ}

def lam (r : Problem) := (r.base+r.σ r.base-1)/2
def c (r : Problem) (i : ℕ) := (i:ℝ)-r.n/2
def κ (r : Problem) := (r.n:ℝ)/4+r.ν/2

theorem Narrow.moving (w : r.Narrow) (i : ℕ) : r.c i ≠ 0 := by
  intro g
  apply w.nz i
  unfold c at g
  unfold diff
  linarith only [g]

def Characters (r : Problem) (μ : ℤ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ) (l s : ℝ) :=
  0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧ ∀ i, i < r.a →
    Strict (r.κ+l*r.c i) (P 0 i) ∧ Strict (-r.κ+l*r.c i) (P 1 i) ∧
    Strict ((9-(μ:ℝ))*r.n/2+(1-s)*r.c i) (P 2 i) ∧
    Strict ((μ:ℝ)*r.n/2-s*r.c i) (R i)

def P (r : Problem) (μ : ℤ) (j : Fin 3) (i : ℕ) : ℤ :=
  if j=0 then wall (r.κ+r.lam*r.c i) (r.c i) else
  if j=1 then wall (-r.κ+r.lam*r.c i) (r.c i) else
  wall ((9-(μ:ℝ))*r.n/2+(1-r.σ r.base)*r.c i) (r.c i)

def R (r : Problem) (μ : ℤ) (i : ℕ) :=
  wall ((μ:ℝ)*r.n/2-r.σ r.base*r.c i) (r.c i)

theorem Narrow.interior (w : r.Narrow) :
    0 < r.lam ∧ r.lam < 1 ∧ 0 < r.σ r.base ∧ r.σ r.base < 1 := by
  unfold lam
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [w.ratio.1,w.ratio.2,w.slope.1,w.slope.2]

end Problem

end
end EPI.Moment.Rotation
