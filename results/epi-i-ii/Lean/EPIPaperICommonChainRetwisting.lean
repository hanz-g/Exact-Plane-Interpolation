import EPI.TailConstants

/-! Integral vertical adjustments recover both endpoint floors. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! Endpoint moments along a regular chain of n internal curves and n+1 edges. -/
def total (n : ℕ) (d : ℕ → ℤ) : ℤ := ∑ i ∈ range n, d i

def left (n : ℕ) (d : ℕ → ℤ) : ℤ := ∑ i ∈ range n, (n-(i:ℤ))*d i

def right (n : ℕ) (d : ℕ → ℤ) : ℤ := ∑ i ∈ range n, ((i:ℤ)+1)*d i

theorem ends (n : ℕ) (d : ℕ → ℤ) :
    left n d+right n d = ((n:ℤ)+1)*total n d := by
  rw [left,right,total,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem left_step (n : ℕ) (d : ℕ → ℤ) :
    left (n+1) d = left n d+total (n+1) d := by
  rw [left,left,total,sum_range_succ,sum_range_succ d]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul]
  rw [← add_assoc,← sum_add_distrib]
  exact congrArg (fun x => x+d n) (sum_congr rfl fun i _ => by ring)

theorem left_congr (he : ∀ i < n, d i = e i) : left n d = left n e :=
  sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]

theorem right_congr (he : ∀ i < n, d i = e i) : right n d = right n e :=
  sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]

def delta (c : ℕ → ℤ) (i : ℕ) := c i-2*c (i+1)+c (i+2)

theorem total_delta (n : ℕ) (c : ℕ → ℤ) :
    total n (delta c) = c 0-c 1-c n+c (n+1) := by
  induction n with
  | zero => rw [total,range_zero,sum_empty];ring
  | succ n ih =>
    rw [total,sum_range_succ,← total,ih,delta]
    ring

theorem left_delta (n : ℕ) (c : ℕ → ℤ) :
    left n (delta c) = (n:ℤ)*c 0-((n:ℤ)+1)*c 1+c (n+1) := by
  induction n with
  | zero => rw [left,range_zero,sum_empty];norm_num
  | succ n ih =>
    rw [left_step,ih,total_delta,Nat.cast_succ]
    ring

theorem right_delta (n : ℕ) (c : ℕ → ℤ) :
    right n (delta c) = c 0-((n:ℤ)+1)*c n+(n:ℤ)*c (n+1) := by
  linarith only [ends n (delta c),left_delta n c,
    congrArg (fun t => ((n:ℤ)+1)*t) (total_delta n c)]
end

section
/-! The representative with degree zero everywhere or degree one on a single component. -/
def dot (k : ℕ) (i : ℕ) : ℤ := if i=k then 1 else 0

theorem left_dot (n k : ℕ) : left n (dot k) = if k<n then (n:ℤ)-k else 0 := by
  simp [left,dot,mul_ite]

theorem right_dot (n k : ℕ) : right n (dot k) = if k<n then (k:ℤ)+1 else 0 := by
  simp [right,dot,mul_ite]

theorem total_dot (n k : ℕ) : total n (dot k) = if k<n then 1 else 0 := by
  simp [total,dot]

def slot (n : ℕ) (a : ℤ) : ℕ := n-(a%((n:ℤ)+1)).toNat

theorem slot_le (n : ℕ) (a : ℤ) : slot n a ≤ n := Nat.sub_le _ _

theorem slot_eq (n : ℕ) (a : ℤ) :
    slot n a = n ↔ a%((n:ℤ)+1) = 0 := by
  have hp : 0 < (n:ℤ)+1 := by omega
  have hl := Int.emod_nonneg a hp.ne'
  have hu := Int.emod_lt_of_pos a hp
  unfold slot
  omega

theorem left_slot (n : ℕ) (a : ℤ) :
    left n (dot (slot n a)) = a%((n:ℤ)+1) := by
  rw [left_dot]
  have hp : 0 < (n:ℤ)+1 := by omega
  have hl := Int.emod_nonneg a hp.ne'
  have hu := Int.emod_lt_of_pos a hp
  unfold slot
  split <;> omega

theorem right_short (n k : ℕ) : 0 ≤ right n (dot k) ∧ right n (dot k) < (n:ℤ)+1 := by
  rw [right_dot]
  split <;> omega

theorem end_floor {x y q r : ℤ} (hr : 0 < r)
    (h : x-r*q = y) (hl : 0 ≤ y) (hu : y < r) :
    q = x/r := by
  have he : x = y + r*q := by linarith
  rw [he,Int.add_mul_ediv_left _ _ hr.ne',Int.ediv_eq_zero_of_lt hl hu,zero_add]
end

section
/-! An integral vertical twist with the two exact floor corrections, for arbitrary signed multidegree. -/
def change (d c : ℕ → ℤ) (i : ℕ) := d i+delta c i

theorem left_change (n : ℕ) (d c : ℕ → ℤ) (h : c 0 = 0) :
    left n (change d c) = left n d-((n:ℤ)+1)*c 1+c (n+1) := by
  have hs : left n (change d c) = left n d + left n (delta c) := by
    simp only [left,change,mul_add,sum_add_distrib]
  rw [hs,left_delta,h]
  ring

theorem right_change (n : ℕ) (d c : ℕ → ℤ) (h : c 0 = 0) (he : c (n+1) = 0) :
    right n (change d c) = right n d-((n:ℤ)+1)*c n := by
  have hs : right n (change d c) = right n d + right n (delta c) := by
    simp only [right,change,mul_add,sum_add_distrib]
  rw [hs,right_delta,h,he]
  ring

def solve (d e : ℕ → ℤ) (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => t
  | i+2 => e i-d i+2*solve d e t (i+1)-solve d e t i

theorem solves (d e : ℕ → ℤ) (t : ℤ) :
    change d (solve d e t) = e := by
  funext i
  simp only [change,delta,solve]
  ring

theorem normalize (n : ℕ) (d : ℕ → ℤ) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧
      c 1 = left n d/((n:ℤ)+1) ∧ c n = right n d/((n:ℤ)+1) ∧
      ∀ i < n, change d c i = dot (slot n (left n d)) i := by
  let e := dot (slot n (left n d))
  let t := left n d/((n:ℤ)+1)
  let c := solve d e t
  have h0 : c 0 = 0 := by simp [c,solve]
  have h1 : c 1 = t := by simp [c,solve]
  have hs : change d c = e := solves d e t
  have he : c (n+1) = 0 := by
    have hm := left_change n d c h0
    rw [hs,h1] at hm
    unfold e t at hm
    rw [left_slot] at hm
    linarith only [hm,Int.emod_add_mul_ediv (left n d) ((n:ℤ)+1)]
  have hr := right_change n d c h0 he
  rw [hs] at hr
  exact ⟨c,h0,he,h1,end_floor (by omega) hr.symm (right_short _ _).1
    (right_short _ _).2,fun i _ => congrFun hs i⟩
end

section
/-! Two adjacent internal components suffice to prescribe arbitrary compatible endpoint weights. -/
theorem left_add (n : ℕ) (d e : ℕ → ℤ) :
    left n (d+e) = left n d+left n e := by
  simp only [left,Pi.add_apply,mul_add,sum_add_distrib]

theorem right_add (n : ℕ) (d e : ℕ → ℤ) :
    right n (d+e) = right n d+right n e := by
  simp only [right,Pi.add_apply,mul_add,sum_add_distrib]

theorem left_smul (n : ℕ) (t : ℤ) (d : ℕ → ℤ) :
    left n (t • d) = t*left n d := by
  rw [left,left,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul];ring

theorem right_smul (n : ℕ) (t : ℤ) (d : ℕ → ℤ) :
    right n (t • d) = t*right n d := by
  rw [right,right,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul];ring

theorem realize (hn : 2 ≤ n) (ht : a+b = ((n:ℤ)+1)*t) :
    ∃ d : ℕ → ℤ, left n d = a ∧ right n d = b ∧ total n d = t ∧
      ∀ i : ℕ, 2 ≤ i → d i = 0 := by
  let x := a-((n:ℤ)-1)*t
  let y := (n:ℤ)*t-a
  let d := x • dot 0 + y • dot 1
  have hl : left n d = a := by
    simp only [d,left_add,left_smul,left_dot]
    simp only [show 0 < n by omega,show 1 < n by omega,ite_true,Nat.cast_zero,Nat.cast_one]
    unfold x y
    ring
  have hr : right n d = b := by
    simp only [d,right_add,right_smul,right_dot]
    simp only [show 0 < n by omega,show 1 < n by omega,ite_true,Nat.cast_zero,Nat.cast_one]
    unfold x y
    linarith
  have hd : total n d = t := by
    apply mul_left_cancel₀ (by omega : (n:ℤ)+1 ≠ 0)
    rw [← ends,hl,hr,ht]
  exact ⟨d,hl,hr,hd,fun i hi => by
    simp [d,dot,show i ≠ 0 by omega,show i ≠ 1 by omega]⟩

theorem change_ends (hn : 2 ≤ n) (d : ℕ → ℤ) (x y : ℤ) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧
      left n (change d c) = left n d+((n:ℤ)+1)*x ∧
      right n (change d c) = right n d+((n:ℤ)+1)*y := by
  let c (i : ℕ) := if i=1 then -x else if i=n then -y else 0
  have h0 : c 0 = 0 := by simp [c,show 0 ≠ n by omega]
  have he : c (n+1) = 0 := by simp [c,show n ≠ 0 by omega]
  have h1 : c 1 = -x := by simp [c]
  have h2 : c n = -y := by simp [c,show n ≠ 1 by omega]
  refine ⟨c,h0,he,?_,?_⟩
  · rw [left_change _ _ _ h0,he,h1];ring
  rw [right_change _ _ _ h0 he,h2];ring
end

end
end EPI.FastChain
