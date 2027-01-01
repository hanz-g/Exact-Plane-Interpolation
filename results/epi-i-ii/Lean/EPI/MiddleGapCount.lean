import EPI.MiddleIndex

/-! The two fibres of the ordered gap function give the fast defect and the dimension of the upper kernel. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line Polynomial

variable {r : Row} {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

def gap (r : Row) (i : Fin r.a) :=
  ordered r.a (level r.a r.deg (total (poles r)) r.lengths) i - right r i

theorem bit (u : Ready r) (i : Fin r.a) : gap r i = 0 ∨ gap r i = 1 := by
  have t := joint u i
  rw [(decrease u).ordered] at t
  unfold gap
  omega

theorem unit_card (u : Ready r) (s : admissible r.a r.b r.p r.q) :
    (#{i : Fin r.a | gap r i = 1}:ℤ) = defect r := by
  rw [← unit_sum u s,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  change (((if gap r i = 1 then 1 else 0):ℕ):ℤ) = gap r i
  rcases bit u i with h|h <;> simp [h]

theorem zero_card (u : Ready r) (s : admissible r.a r.b r.p r.q) :
    (#{i : Fin r.a | gap r i = 0}:ℤ) = r.a-defect r := by
  have x : #{i : Fin r.a | gap r i = 0} + #{i : Fin r.a | gap r i = 1} = r.a := by
    have v (i : Fin r.a) : (gap r i = 1) ↔ ¬gap r i = 0 := by have := bit u i; omega
    simp only [v,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have := unit_card u s
  omega

theorem kernel_card (u : Ready r) (s : admissible r.a r.b r.p r.q) (v : ∀ i, b i ≠ 0) :
    Module.finrank K (LinearMap.ker (jets r b (r.deg+1))) = #{i : Fin r.a | gap r i = 0} := by
  exact Int.ofNat_injective ((kernel_exact u s v).trans (zero_card u s).symm)

end One

end
end EPI.Tail.Middle
