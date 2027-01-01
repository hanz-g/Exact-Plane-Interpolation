import EPIPaperICommonChainRetwisting

/-! Endpoint moments on the two sheets, ramified subdivision and all four-pole columns. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! Normalized moments, simultaneous vertical shifts, and the floored pole orders. -/
def Indexed (n : ℕ) (x : ℚ) : Prop := ∃ a : ℤ, (a:ℚ) = ((n:ℚ)+1)*x

structure Ends (n : ℕ) (d : ℕ → ℤ) (x y : ℚ) : Prop where
  l : (left n d:ℚ) = ((n:ℚ)+1)*x
  r : (right n d:ℚ) = ((n:ℚ)+1)*y

variable {x y u v : ℚ}

theorem Ends.add (h : Ends n d x y) (g : Ends n e u v) :
    Ends n (d+e) (x+u) (y+v) := by
  constructor
  · rw [left_add,Int.cast_add,h.l,g.l,mul_add]
  rw [right_add,Int.cast_add,h.r,g.r,mul_add]

theorem Ends.scale (h : Ends n d x y) (t : ℤ) :
    Ends n (t • d) (t*x) (t*y) := by
  constructor
  · rw [left_smul,Int.cast_mul,h.l]; ring
  rw [right_smul,Int.cast_mul,h.r]; ring

theorem Ends.sub (h : Ends n d x y) (g : Ends n e u v) :
    Ends n (d-e) (x-u) (y-v) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

theorem Ends.sum (h : Ends n d x y) : (total n d:ℚ) = x+y := by
  apply mul_left_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)
  rw [mul_add,← h.l,← h.r,← Int.cast_add,ends]
  push_cast
  rfl

theorem Ends.shift (h : Ends n d x y) (hn : 2 ≤ n) (a b : ℤ) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧ Ends n (change d c) (x+a) (y+b) := by
  obtain ⟨c,h₀,he,hl,hr⟩ := change_ends hn d a b
  refine ⟨c,h₀,he,?_,?_⟩
  · rw [hl];push_cast;rw [h.l,mul_add]
  rw [hr];push_cast;rw [h.r,mul_add]

theorem floor_order (h : (a:ℚ) = ((n:ℚ)+1)*x) : a/((n:ℤ)+1) = ⌊x⌋ := by
  have hx : x = (a:ℚ)/↑(n+1 : ℕ) := by
    rw [eq_div_iff (by positivity),h,Nat.cast_succ,mul_comm]
  rw [hx,Int.floor_div_natCast,Int.floor_intCast,Nat.cast_succ]

theorem Ends.poles (h : Ends n d x y) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧
      c 1 = ⌊x⌋ ∧ c n = ⌊y⌋ ∧ ∀ i < n, change d c i = dot (slot n (left n d)) i := by
  rw [← floor_order h.l,← floor_order h.r]
  exact normalize n d
end

section
/-! One choice on the double cover gives all columns and both scalar tests. -/
variable {x₀ y₀ x₁ y₁ x y : ℚ}

theorem split (hn : 2 ≤ n) (h : Ends n d (x₀+x₁) (y₀+y₁))
    (hi : Indexed n x₀) (ht : x₀+y₁=t) :
    ∃ a b : ℕ → ℤ, a+b=d ∧ Ends n a x₀ y₁ ∧ Ends n b x₁ y₀ ∧ total n a = t := by
  obtain ⟨w,hw⟩ := hi
  let z := ((n:ℤ)+1)*t-w
  obtain ⟨a,hl,hr,hs,_⟩ := realize (a:=w) (b:=z) (t:=t) hn (by unfold z;ring)
  have ha : Ends n a x₀ y₁ := by
    constructor
    · rw [hl,hw]
    rw [hr]
    unfold z
    push_cast
    rw [hw,← ht]
    ring
  exact ⟨a,d-a,add_sub_cancel _ _,ha,by simpa using h.sub ha,hs⟩

def col (s a b : ℕ → ℤ) (N j : ℕ) :=
    s + ((N:ℤ)-j) • a + (j:ℤ) • b

def pole (x u v : ℚ) (N j : ℕ) : ℚ := x + ((N:ℚ)-j)*u + j*v

theorem Ends.column (hs : Ends n e x y)
    {a b : ℕ → ℤ} (ha : Ends n a x₀ y₁) (hb : Ends n b x₁ y₀)
    {N j : ℕ} (hj : j ≤ N) :
    Ends n (col e a b N j) (pole x x₀ x₁ N j) (pole y y₀ y₁ N (N-j)) := by
  have hh := (hs.add (ha.scale ((N:ℤ)-j))).add (hb.scale j)
  simp only [pole,Nat.cast_sub hj]
  push_cast at hh
  rw [show y + ((N:ℚ) - (N-j))*y₀ + (N-j)*y₁ = y + (N-j)*y₁ + j*y₀ by ring]
  exact hh

theorem all_columns (hn : 2 ≤ n) (h : Ends n d (x₀+x₁) (y₀+y₁))
    (hi : Indexed n x₀) (ht : x₀+y₁=t) :
    ∃ a b : ℕ → ℤ, a+b=d ∧ total n a=t ∧
      ∀ {s : ℕ → ℤ} {u v : ℚ}, Ends n s u v → ∀ (N j : ℕ), j ≤ N →
        ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧
          c 1 = ⌊pole u x₀ x₁ N j⌋ ∧ c n = ⌊pole v y₀ y₁ N (N-j)⌋ ∧
          ∀ i < n, change (col s a b N j) c i = dot (slot n (left n (col s a b N j))) i := by
  obtain ⟨a,b,hab,ha,hb,hc⟩ := split hn h hi ht
  exact ⟨a,b,hab,hc,fun hs _ _ hj => (hs.column ha hb hj).poles⟩
end

section
/-! Ramified subdivision leaves the two normalized endpoint moments unchanged. -/
def stretch (n k : ℕ) (d : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range n, d i*dot (k*(i+1)-1) j

theorem stretched {f : ℕ → ℤ} (hk : 0 < k) (hr : r+1=k*(n+1)) :
    ∑ j ∈ range r, f j*stretch n k d j = ∑ i ∈ range n, f (k*(i+1)-1)*d i := by
  simp only [stretch,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have ht : k*(i+1) < k*(n+1) := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ (mem_range.mp hi)) hk
  have hp : 0 < k*(i+1) := Nat.mul_pos hk (Nat.succ_pos i)
  rw [←hr] at ht
  have hs : k*(i+1)-1<r :=
    (Nat.sub_lt hp Nat.one_pos).trans_le (Nat.lt_succ_iff.mp ht)
  simp [dot,mul_ite,hs]

theorem subdivide (hk : 0 < k) (hr : r+1=k*(n+1)) (d : ℕ → ℤ) :
    left r (stretch n k d) = k*left n d ∧
    right r (stretch n k d) = k*right n d := by
  have he : (r:ℤ)+1=k*((n:ℤ)+1) := by exact_mod_cast hr
  constructor
  · rw [left,left,stretched hk hr,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (Nat.mul_pos hk (Nat.succ_pos i)),Nat.cast_mul,Nat.cast_succ,Nat.cast_one]
    linear_combination d i * he
  rw [right,right,stretched hk hr,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.mul_pos hk (Nat.succ_pos i)),Nat.cast_mul,Nat.cast_succ,Nat.cast_one]
  ring

theorem Ends.stretch {x y : ℚ} (h : Ends n d x y) (hk : 0 < k) (hr : r+1=k*(n+1)) :
    Ends r (FastChain.stretch n k d) x y := by
  have he : (r:ℚ)+1=k*((n:ℚ)+1) := by exact_mod_cast hr
  constructor
  · rw [(subdivide hk hr _).1,Int.cast_mul,Int.cast_natCast,h.l,he,mul_assoc]
  rw [(subdivide hk hr _).2,Int.cast_mul,Int.cast_natCast,h.r,he,mul_assoc]
end

section
/-! Only the residue at one oriented end and the sum on the pair have to be fixed. -/
variable {x y : ℚ}

theorem index_of_dvd (h : x.den ∣ n+1) : Indexed n x := by
  obtain ⟨q,hq⟩ := h
  refine ⟨(q:ℤ)*x.num,?_⟩
  change n.succ = _ at hq
  rw [← Nat.cast_succ,hq,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.den_mul_eq_num x]
  ring

def Adjust (n : ℕ) (d : ℕ → ℤ) (x y : ℚ) : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧ Ends n (change d c) x y

theorem adjust (hn : 2 ≤ n) (ht : x+y=t)
    (hr : (right n d:ℚ) = ((n:ℚ)+1)*(y+b)) : Adjust n d x y := by
  let u := (total n d:ℚ)-(y+b)
  have he : Ends n d u (y+b) := by
    refine ⟨?_,hr⟩
    have hm := congrArg (Int.cast (R:=ℚ)) (ends n d)
    push_cast at hm
    unfold u
    linarith only [hr,hm]
  have hu : u + ((t-total n d+b:ℤ):ℚ) = x := by
    unfold u
    push_cast
    rw [← ht]
    ring
  simpa only [Adjust,hu,Int.cast_neg,add_neg_cancel_right] using
    he.shift hn (t-total n d+b) (-b)

theorem Adjust.base_change (h : Adjust n d x y) (hk : 0 < k) (hr : r+1=k*(n+1)) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ c (n+1) = 0 ∧ Ends r (stretch n k (change d c)) x y := by
  obtain ⟨c,h₀,he,hc⟩ := h
  exact ⟨c,h₀,he,hc.stretch hk hr⟩
end

end
end EPI.FastChain
