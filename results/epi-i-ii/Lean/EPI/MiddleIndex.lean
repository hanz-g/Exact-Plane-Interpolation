import EPI.MiddleBoth
import EPI.MiddleQuota
import EPI.MiddleOpposite

/-! The sum of the ordered gaps is the fast defect in Paper I. No condition on the smallest lower degree is imposed. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line Polynomial

variable {r : Row} {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

def defect (r : Row) := fast r.d r.m r.a (floorSum r.b (speed r.p r.q))

theorem index (u : Ready r) (s : admissible r.a r.b r.p r.q) :
    balance r.a (right r) (level r.a r.deg (total (poles r)) r.lengths) = -defect r := by
  let t := level r.a r.deg (total (poles r)) r.lengths
  have g (i : ℕ) (w : i ∈ range r.a) :
      right r (r.a-1-i)-t (r.a-1-i) =
        (r.deg+4*r.n-1)+(i:ℤ)+cut r i-r.quota (r.a-1-i) := by
    have k := mem_range.mp w
    unfold t level
    rw [r.quota_eq,capacity,show r.a-1-(r.a-1-i) = i by omega,total_eq u]
    change right r (r.n-i) - _ = _
    ring
  have d : (∑ i ∈ range r.a, (i:ℤ)) * 2 = (r.a:ℤ)*r.n := by
    have h := congrArg (fun k : ℕ => (k:ℤ)) (sum_range_id_mul_two r.a)
    simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at h
    exact h
  change (∑ i : Fin r.a, (right r i.val-t i.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => right r i-t i),
    ← sum_range_reflect (fun i => right r i-t i)]
  rw [sum_congr (g:=fun i : ℕ => (r.deg+4*r.n-1)+(i:ℤ)+cut r i-r.quota (r.a-1-i)) rfl g,
    sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,cancel u,
    sum_range_reflect,quota_sum s,defect,Row.deg]
  have n : (r.n:ℤ) = r.a-1 := by unfold Row.n; have := u.size; omega
  rw [n] at d ⊢
  have f := fast_double r.d r.m r.a (floorSum r.b (speed r.p r.q))
  linarith only [d,f]

theorem kernel_exact (u : Ready r) (s : admissible r.a r.b r.p r.q) (v : ∀ i, b i ≠ 0) :
    (Module.finrank K (LinearMap.ker (jets r b (r.deg+1))):ℤ) = r.a-defect r := by
  rw [kernel u v,index u s,sub_eq_add_neg]

theorem unit_sum (u : Ready r) (s : admissible r.a r.b r.p r.q) :
    (∑ i : Fin r.a, (ordered r.a (level r.a r.deg (total (poles r)) r.lengths) i -
      right r i)) = defect r := by
  have h := sum_gaps r.a (right r) (level r.a r.deg (total (poles r)) r.lengths)
  simp_rw [(decrease u).ordered] at h
  rw [h,index u s,neg_neg]

end One

end
end EPI.Tail.Middle
