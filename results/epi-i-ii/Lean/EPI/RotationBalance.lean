import EPI.RotationChoice

/-! Reflection of the two long poles and the short pair computes the signed index without truncating the column degrees. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Moment.Line

namespace Family

variable {r : Family} {i : ℕ}

theorem Coherent.opposite (u : r.Coherent) (w : i < r.a) :
    r.P 0 i+r.P 1 (r.n-i) = 0-1 := by
  apply complementary_floors _ ((u.strict (r.n-i) (by unfold n; omega)).2 1)
  change r.κ+r.z i/2+(-r.κ+r.z (r.n-i)/2) = _
  rw [z,z,reverse w,Int.cast_zero]
  ring

def cut (r : Family) (i : ℕ) := ⌊r.z i+1/2⌋

theorem Coherent.cancel (u : r.Coherent) : ∑ i ∈ range r.a, r.cut i = 0 := by
  have g := sum_range_reflect r.cut r.a
  have h : ∑ i ∈ range r.a, r.cut (r.a-1-i) = ∑ i ∈ range r.a, -r.cut i := by
    refine sum_congr rfl fun i t => ?_
    have w := mem_range.mp t
    have k : r.n-i < r.a := by unfold n; omega
    have b := u.opposite k
    rw [show r.n-(r.n-i)=i by unfold n; omega] at b
    change r.cut (r.n-i) = _
    unfold cut
    have := u.opposite w
    have := u.long i
    have := u.long (r.n-i)
    omega
  rw [g,sum_neg_distrib] at h
  omega

def capacityLevel (r : Family) := level r.a r.e (total r.P) r.q

def index (r : Family) := balance r.a r.R r.capacityLevel

theorem Coherent.index_double (u : r.Coherent) :
    2*r.index = r.a*(2*r.e+9*r.a-11) - 2*∑ i ∈ range r.a, (r.q i:ℤ) := by
  have g (i : ℕ) (w : i ∈ range r.a) :
      r.R (r.a-1-i)-r.capacityLevel (r.a-1-i) =
        (r.e+4*r.n-1)+(i:ℤ)+r.cut i-(r.q (r.a-1-i):ℤ) := by
    have k := mem_range.mp w
    unfold capacityLevel Line.level Moment.capacity
    rw [show r.a-1-(r.a-1-i) = i by omega]
    change r.R (r.n-i) - _ = _
    unfold cut
    linarith only [u.real_total k]
  have d : (∑ i ∈ range r.a, (i:ℤ)) * 2 = (r.a:ℤ)*r.n := by
    have h := congrArg (fun k : ℕ => (k:ℤ)) (sum_range_id_mul_two r.a)
    simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at h
    exact h
  unfold index balance
  rw [Fin.sum_univ_eq_sum_range (fun i => r.R i-r.capacityLevel i),
    ← sum_range_reflect (fun i => r.R i-r.capacityLevel i)]
  rw [sum_congr (g:=fun i : ℕ => (r.e+4*r.n-1)+(i:ℤ)+r.cut i-(r.q (r.a-1-i):ℤ)) rfl g,
    sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,u.cancel,
    sum_range_reflect (fun i => (r.q i:ℤ))]
  have n : (r.n:ℤ) = r.a-1 := by unfold n; have := u.size; omega
  rw [n] at d ⊢
  linarith only [d]

theorem Simultaneous.kernel (h : r.Simultaneous) {K : Type*} [Field K] [CharZero K]
    {b : Fin 3 → K} (v : ∀ i, b i ≠ 0) :
    (Module.finrank K (LinearMap.ker (r.jets b (r.e+1))):ℤ) = r.a+r.index := by
  rw [jets,(clear_chain v r.increasing).gap_formula r.nested r.decreasing h.2,
    sum_gaps,sub_neg_eq_add]
  rfl

end Family

end
end EPI.Moment.Rotation
