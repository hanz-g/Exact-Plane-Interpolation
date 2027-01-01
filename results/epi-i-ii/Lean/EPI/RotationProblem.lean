import EPI.RotationAvoid

/-! The narrow bracket on the nominal slopes and the scalar degree. The admissible perturbation interval is open. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Tail Filter Topology

/-- The homogeneous problem is independent of the particular ten-point
degree except for the scalar degree and the long scalar character. -/
structure Problem where
  a : ℕ
  b : ℕ
  e : ℤ
  ν : ℤ
  z : ℚ

namespace Problem

def n (r : Problem) := r.a-1
def base (r : Problem) := (r.b:ℝ)/r.a
def T (r : Problem) := 1/(r.z:ℝ)
def σ (r : Problem) (t : ℝ) := t-r.z*t^2
def δ (r : Problem) (t : ℝ) := (r.e:ℝ)+(9-t+r.σ t)*r.n/2
def ε (r : Problem) (t : ℝ) := t*r.a-r.b
def small (r : Problem) (t : ℝ) := t/2-r.δ t-r.ε t/2
def d (r : Problem) := (r.a:ℝ)-r.b/r.T
def D (r : Problem) (t : ℝ) := r.δ t-1/2-r.σ t*r.n + t*r.d
def diff (r : Problem) (i : ℕ) : ℝ := 2*(i:ℝ)-r.n

structure Narrow (r : Problem) : Prop where
  size : 2 ≤ r.a
  even : 2 ∣ r.a
  speed : 1/3 < (r.z:ℝ)
  ratio : 2.38 < r.base ∧ r.base < 2.403
  slope : 0.019 < r.σ r.base ∧ r.σ r.base < 0.060
  loss : 0.761 < r.δ r.base ∧ r.δ r.base < 0.8385

structure Near (r : Problem) (t : ℝ) : Prop where
  narrow : r.Narrow
  change : r.base < t
  ratio : 2.38 < t ∧ t < 2.403
  slope : 0.019 < r.σ t ∧ r.σ t < 0.060
  loss : 0.761 < r.δ t ∧ r.δ t < 0.8385
  drift : 0 < r.ε t ∧ r.ε t < 0.0004

def Free (r : Problem) (t : ℝ) : Prop :=
  ∀ i, i < r.a → 0 < Int.fract (r.diff i * r.σ t) ∧
    0 < Int.fract (r.diff i * (t+r.σ t-1))

variable {r : Problem} {t : ℝ}

theorem Narrow.base_eq (u : r.Narrow) : r.base*r.a = r.b :=
  div_mul_cancel₀ _ (by have := u.size; exact_mod_cast (show r.a ≠ 0 by omega))

theorem Narrow.nz (u : r.Narrow) (i : ℕ) : r.diff i ≠ 0 := by
  have := u.size
  have := u.even
  have v : 2*i ≠ r.n := by unfold n; omega
  exact sub_ne_zero.mpr (by exact_mod_cast v)

theorem Narrow.continuous (u : r.Narrow) :
    ∀ᶠ y in 𝓝 r.base, r.base < y → r.Near y := by
  have s : ContinuousAt r.σ r.base := by unfold σ; fun_prop
  have d : ContinuousAt r.δ r.base := by unfold δ σ; fun_prop
  have p : ContinuousAt r.ε r.base := by unfold ε; fun_prop
  have h : r.ε r.base < 0.0004 := by rw [ε,u.base_eq]; norm_num
  filter_upwards [(tendsto_order.mp s.tendsto).1 _ u.slope.1,
    (tendsto_order.mp s.tendsto).2 _ u.slope.2,
    (tendsto_order.mp d.tendsto).1 _ u.loss.1,
    (tendsto_order.mp d.tendsto).2 _ u.loss.2,
    (tendsto_order.mp p.tendsto).2 _ h,gt_mem_nhds u.ratio.2] with y a b c f g k
  intro w
  have v : 0 < (r.a:ℝ) := by have := u.size; exact_mod_cast (show 0 < r.a by omega)
  refine ⟨u,w,⟨u.ratio.1.trans w,k⟩,⟨a,b⟩,⟨c,f⟩,?_,g⟩
  unfold ε
  linarith only [mul_lt_mul_of_pos_right w v,u.base_eq]

end Problem

end
end EPI.Moment.Rotation
