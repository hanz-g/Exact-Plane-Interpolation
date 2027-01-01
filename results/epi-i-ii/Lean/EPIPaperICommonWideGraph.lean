import EPIPaperICommonWideSeries
import EPI.RotationRectangle

/-! Weak nominal endpoints, signed level correction and end congruence -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology

open EPI.Moment.Line
open EPI.Moment.Rotation.Profile (prefix_iff prefix_card)
open Problem
variable {r : Problem} {t H : ℝ}


section
/-! Weak nominal endpoints in Section 6, without any imposed lower cutoff on the short slope -/
/-- Use H = 0.84 for both tests and H = 0.90 for the upper test. -/
structure Window (r : Problem) (H : ℝ) : Prop where
  size : 2 ≤ r.a
  even : 2 ∣ r.a
  ratio : 2.37 ≤ r.base
  slope : 0 < r.σ r.base ∧ r.σ r.base ≤ 1/15
  cap : r.base+r.σ r.base ≤ 2.472
  nominal : 0.74 ≤ r.δ r.base ∧ r.δ r.base ≤ H
  upper : H ≤ 0.90

namespace Window

theorem two (w : Window r H) : (2:ℝ) ≤ r.a := by exact_mod_cast w.size
theorem apos (w : Window r H) : 0 < (r.a:ℝ) := by linarith only [w.two]
theorem base_eq (w : Window r H) : r.base*r.a = r.b := div_mul_cancel₀ _ w.apos.ne'
theorem positive (w : Window r H) : 0 < r.base := by linarith only [w.ratio]
theorem slow (w : Window r H) : 2 ≤ r.b := by
  have p : (2:ℝ) ≤ r.b := by
    rw [← w.base_eq]
    nlinarith only [w.two,w.ratio]
  exact_mod_cast p

theorem count (w : Window r H) : (r.n:ℝ) = r.a-1 := by
  have := w.size
  unfold n
  rw [Nat.cast_sub (by omega),Nat.cast_one]

theorem moving (w : Window r H) (i : ℕ) : r.c i ≠ 0 := by
  have := w.size
  have := w.even
  have g : 2*i ≠ r.n := by unfold n; omega
  have b : (2:ℝ)*i ≠ (r.n:ℝ) := by exact_mod_cast g
  unfold c
  intro h
  exact b (by linarith only [h])

theorem product (w : Window r H) : 1/2 < r.base*r.z ∧ r.base*r.z < 1 := by
  have p := w.slope
  unfold σ at p
  constructor
  · apply (mul_lt_mul_iff_right₀ w.positive).mp
    linarith only [p.2,w.ratio]
  apply (mul_lt_mul_iff_right₀ w.positive).mp
  linarith only [p.1]

theorem speed_pos (w : Window r H) : 0 < (r.z:ℝ) := by
  apply (mul_lt_mul_iff_right₀ w.positive).mp
  linarith only [w.product.1]
theorem Tpos (w : Window r H) : 0 < r.T := one_div_pos.mpr w.speed_pos
theorem unit (w : Window r H) : r.T*(r.z:ℝ) = 1 := one_div_mul_cancel w.speed_pos.ne'
theorem base_lt (w : Window r H) : r.base < r.T :=
  (lt_div_iff₀ w.speed_pos).mpr w.product.2

theorem physical (w : Window r H) : r.T*r.d = r.T*r.a-r.b := by
  rw [d,mul_sub,mul_div_cancel₀ _ w.Tpos.ne']

end Window
end

section
/-! Move to the right on the physical graph by a specified rational perturbation -/
structure Shift (r : Problem) (H t : ℝ) : Prop where
  start : Window r H
  change : r.base < t
  Tgt : t < r.T
  step : (t-r.base)*r.a < 0.00001

theorem Window.shift (w : Window r H) {η : ℝ} (h : 0 < η) :
    ∃ t : ℚ, Shift r H t ∧ (t:ℝ)-r.base < η := by
  have g : 0 < (0.00001:ℝ)/r.a := div_pos (by norm_num) w.apos
  obtain ⟨t,p,v⟩ := exists_rat_btwn
    (lt_min w.base_lt (lt_add_of_pos_right r.base (lt_min h g)))
  obtain ⟨a,b⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr (lt_min_iff.mp v).2)
  exact ⟨t,⟨w,p,(lt_min_iff.mp v).1,(lt_div_iff₀ w.apos).mp b⟩,a⟩

namespace Shift

theorem tpos (w : Shift r H t) : 0 < t := w.start.positive.trans w.change
theorem product (w : Shift r H t) : t*r.z < 1 := (lt_div_iff₀ w.start.speed_pos).mp w.Tgt
theorem spos (w : Shift r H t) : 0 < r.σ t := by
  unfold σ
  linarith only [mul_lt_mul_of_pos_left w.product w.tpos]

theorem motion (w : Shift r H t) :
    0 < r.σ r.base-r.σ t ∧ r.σ r.base-r.σ t < t-r.base ∧
    0 < r.lift t-r.lam ∧ r.lift t-r.lam < t-r.base := by
  have a : 1 < (t+r.base)*r.z := by
    linarith only [mul_lt_mul_of_pos_right w.change w.start.speed_pos,w.start.product.1]
  have b : (t+r.base)*r.z < 2 := by linarith only [w.product,w.start.product.2]
  have p := mul_pos (sub_pos.mpr w.change) (sub_pos.mpr a)
  have q := mul_pos (sub_pos.mpr w.change) (sub_pos.mpr b)
  unfold lift lam σ
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p,q,w.change]

theorem step_lt (w : Shift r H t) : t-r.base < 0.00001 := by
  nlinarith only [w.step,w.start.two,w.change]

theorem drift (w : Shift r H t) : 0 < r.ε t ∧ r.ε t < 0.00001 := by
  have e : r.ε t = (t-r.base)*r.a := by rw [ε,sub_mul,w.start.base_eq]
  rw [e]
  exact ⟨mul_pos (sub_pos.mpr w.change) w.start.apos,w.step⟩

end Shift
end

section
/-! The level displacement has a sign even at the closed lower endpoint -/
/-- This factorization uses the nominal ratio only at the final step. -/
theorem Window.displacement (w : Window r H) (t : ℝ) :
    r.D t = r.δ r.base - 1/2 + r.σ t +
      (t-r.base) * (r.z * (t+r.n*(t-r.base)/2)) := by
  unfold D δ σ d T
  rw [one_div (r.z:ℝ),div_inv_eq_mul,w.count,← w.base_eq]
  ring

namespace Shift

theorem factor (w : Shift r H t) :
    0 < r.z * (t+r.n*(t-r.base)/2) ∧ r.z * (t+r.n*(t-r.base)/2) ≤ r.a := by
  have a := w.start.speed_pos
  have b := w.tpos
  have d := sub_pos.mpr w.change
  have l : (r.z:ℝ)*(t-r.base) < 1 := by
    linarith only [w.product,w.start.product.1]
  constructor
  · positivity
  rw [w.start.count]
  linarith only [mul_le_mul_of_nonneg_right l.le (sub_nonneg.mpr
    (show (1:ℝ) ≤ r.a by linarith only [w.start.two])),w.product,w.start.two]

theorem level (w : Shift r H t) :
    0.24+r.σ t ≤ r.D t ∧ r.D t ≤ H-1/2+0.00001+r.σ t := by
  rw [w.start.displacement]
  constructor
  · linarith only [w.start.nominal.1,mul_pos (sub_pos.mpr w.change) w.factor.1]
  linarith only [w.start.nominal.2,w.step,
    mul_le_mul_of_nonneg_left w.factor.2 (sub_pos.mpr w.change).le]

end Shift
end

section
/-! Recover the two harmonic scales and both rotation bounds on the perturbed graph -/
namespace Shift

theorem harmonic_mul (w : Shift r H t) : r.T*r.σ t = t*(r.T-t) := by
  unfold σ
  rw [mul_sub,← mul_assoc,w.start.unit]
  ring

theorem steep (w : Shift r H t) : r.σ t < r.T-t := by
  apply (mul_lt_mul_iff_right₀ w.start.Tpos).mp
  rw [w.harmonic_mul]
  exact mul_lt_mul_of_pos_right w.Tgt (sub_pos.mpr w.Tgt)

theorem harmonic (w : Shift r H t) : 1/r.σ t = 1/t+1/(r.T-t) := by
  have ht := w.tpos.ne'
  have hs := w.spos.ne'
  have hd := (sub_pos.mpr w.Tgt).ne'
  field_simp
  linarith only [w.harmonic_mul]

theorem excess (w : Shift r H t) :
    0 ≤ t*r.d-r.σ t*r.a ∧ t*r.d-r.σ t*r.a ≤ r.ε t := by
  have c : r.T * (t*r.d-r.σ t*r.a) = t * r.ε t := by
    unfold ε
    linear_combination t * w.start.physical - r.a * w.harmonic_mul
  constructor
  · apply (mul_le_mul_iff_right₀ w.start.Tpos).mp
    rw [c,mul_zero]
    exact (mul_pos w.tpos w.drift.1).le
  apply (mul_le_mul_iff_right₀ w.start.Tpos).mp
  rw [c]
  exact (mul_lt_mul_of_pos_right w.Tgt w.drift.1).le


def frame (w : Shift r H t) : Frame :=
  ⟨t,r.σ t,r.T-t,r.d,r.D t,1/2-(t+r.σ t-1)*r.n/2,w.start.ratio.trans w.change.le,
    ⟨w.spos,by linarith only [w.motion.1,w.start.slope.2]⟩,w.steep,w.harmonic,
    by linarith only [w.step_lt,w.motion.1,w.start.cap],
    ⟨w.level.1,by linarith only [w.level.2,w.start.upper]⟩⟩

theorem common (w : Shift r 0.84 t) : w.frame.Common := by
  change r.D t ≤ 0.34001+r.σ t
  linarith only [w.level.2]

end Shift
end

section
/-! The two end defects add to an integer after subtracting one turn -/
namespace Shift

theorem drift_split (w : Shift r H t) : w.frame.excess r.a = r.ε t := by
  change t*r.d+(r.T-t)*r.d-(r.T-t)*r.a = t*r.a-r.b
  linarith only [w.start.physical]

theorem bonus (w : Shift r H t) : w.frame.endBonus r.a =
    r.ε t-(t*r.d-r.σ t*r.a) := by
  change (r.T-t)*r.d+(r.σ t-(r.T-t))*r.a = _
  unfold ε
  linarith only [w.start.physical]

theorem ends (w : Shift r H t) : w.frame.Ends r.a := by
  refine ⟨?_,by rw [w.bonus]; exact sub_nonneg.mpr w.excess.2,
    by rw [w.drift_split]; exact w.drift.2.le,?_⟩
  · have u : r.D t-t*r.d = w.frame.c + ((r.e+4*r.n-1:ℤ):ℝ) := by
      simp only [frame,D,δ]
      push_cast
      ring
    exact (congrArg Int.fract u).trans (Int.fract_add_intCast _ _)
  refine ⟨2*r.e+9*r.n+1-r.b,?_⟩
  rw [w.bonus]
  simp only [Frame.ω,frame,D,δ,ε]
  push_cast
  rw [w.start.count]
  ring

def series (w : Shift r H t) (ξ : ℝ) : Series :=
  ⟨r.a,r.b,r.e,r.ν,ξ,w.frame⟩

theorem series_T (w : Shift r H t) (ξ : ℝ) : (w.series ξ).T = r.T := by
  change t+(r.T-t) = r.T
  ring

theorem coherent (w : Shift r H t) (ξ : ℝ) (h : (w.series ξ).Nonintegral) :
    (w.series ξ).Coherent := by
  refine ⟨by change 0 < r.a; have := w.start.size; omega,w.start.even,?_,rfl,rfl,h⟩
  rw [w.series_T]
  exact w.start.physical

end Shift
end

end
end EPI.Moment.Rotation.Wide
