import EPI.MomentGap
import EPI.MomentAccepted
import EPI.MomentLift

/-! The two direct certificates control the actual Taylor maps in a cleared frame. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

open EPI.Moment.Line Polynomial

namespace Row

def lengths (r : Row) (i : ℕ) := (r.quota i).toNat

variable {r : Row} {K : Type*} [Field K] [CharZero K] {C : ℕ → K[X]}

theorem quota_eq (r : Row) : (fun i => (r.lengths i : ℤ)) = r.quota := by
  funext i
  exact Int.toNat_of_nonneg (le_max_left 0 _)

theorem nested (r : Row) : Nested r.a r.lengths := by
  intro i k h _
  apply Int.toNat_le_toNat
  unfold quota
  exact max_le_max le_rfl (sub_le_sub_left (Int.ofNat_le.mpr
    (Nat.div_le_div_right (Nat.mul_le_mul_left r.q (by omega)))) _)

theorem lower_injective (s : r.Slopes) (h : r.Lower) (c : Chain r.a r.lowL C) :
    Function.Injective (taylorJets r.a r.deg r.lowL r.lowR C r.lengths) := by
  apply c.lower r.nested (low_decreasing s)
  unfold level
  rw [quota_eq]
  exact h

theorem upper_surjective (s : r.Slopes) (h : r.Upper) (c : Chain r.a r.highL C) :
    Function.Surjective (taylorJets r.a (r.deg+1) r.highL r.highR C r.lengths) := by
  apply c.upper r.nested (high_decreasing s)
  unfold level
  rw [quota_eq]
  exact reverse h

end Row

end
end EPI.Tail.Middle
