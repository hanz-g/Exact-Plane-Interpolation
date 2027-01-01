import EPI.RotationFree

/-! Recover the tilted comparison profile from the small perturbation. Its two endpoint errors split the drift into positive parts. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace Problem

variable {r : Problem} {t : ℝ}

theorem Narrow.physical (u : r.Narrow) : r.T*r.d = r.T*r.a-r.b := by
  rw [d,mul_sub,mul_div_cancel₀ _ u.Tpos.ne']

theorem Near.harmonic_mul (w : r.Near t) : r.T*r.σ t = t*(r.T-t) := by
  unfold σ
  rw [mul_sub,← mul_assoc,w.narrow.unit]
  ring

theorem Near.steep (w : r.Near t) : r.σ t < r.T-t := by
  apply (mul_lt_mul_iff_right₀ w.narrow.Tpos).mp
  rw [w.harmonic_mul]
  exact mul_lt_mul_of_pos_right w.Tgt (sub_pos.mpr w.Tgt)

theorem Near.harmonic (w : r.Near t) : 1/r.σ t = 1/t+1/(r.T-t) := by
  have ht := w.tpos.ne'
  have hs := w.spos.ne'
  have hd := (sub_pos.mpr w.Tgt).ne'
  field_simp
  linarith only [w.harmonic_mul]

theorem Near.excess (w : r.Near t) :
    0 ≤ t*r.d-r.σ t*r.a ∧ t*r.d-r.σ t*r.a ≤ r.ε t := by
  have c : r.T * (t*r.d-r.σ t*r.a) = t * r.ε t := by
    unfold ε
    linear_combination t * w.narrow.physical - r.a * w.harmonic_mul
  constructor
  · apply (mul_le_mul_iff_right₀ w.narrow.Tpos).mp
    rw [c,mul_zero]
    exact (mul_pos w.tpos w.drift.1).le
  apply (mul_le_mul_iff_right₀ w.narrow.Tpos).mp
  rw [c]
  exact (mul_lt_mul_of_pos_right w.Tgt w.drift.1).le

theorem Narrow.count (u : r.Narrow) : (r.n:ℝ) = r.a-1 := by
  have := u.size
  unfold n
  rw [Nat.cast_sub (by omega),Nat.cast_one]

theorem Near.level (w : r.Near t) :
    0.261+r.σ t ≤ r.D t ∧ r.D t ≤ 0.339+r.σ t := by
  rw [D,w.narrow.count]
  constructor <;> linarith only [w.excess.1,w.excess.2,w.drift.2,w.loss.1,w.loss.2]

def Near.profile (w : r.Near t) : Profile :=
  ⟨t,r.σ t,r.T-t,r.d,r.D t,1/2-(t+r.σ t-1)*r.n/2,t+r.σ t-2,
    ⟨w.ratio.1.le,w.ratio.2.le⟩,⟨w.slope.1.le,w.slope.2.le⟩,w.steep,w.harmonic,
    by constructor <;> linarith only [w.ratio.1,w.ratio.2,w.slope.1,w.slope.2],w.level⟩

def Near.family (w : r.Near t) (μ : ℤ) : Family :=
  ⟨r.a,r.b,r.e,r.ν,μ,w.profile⟩

theorem Near.family_T (w : r.Near t) (μ : ℤ) : (w.family μ).T = r.T := by
  change t+(r.T-t) = r.T
  ring

end Problem

end
end EPI.Moment.Rotation
