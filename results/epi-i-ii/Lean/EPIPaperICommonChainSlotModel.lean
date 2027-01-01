import EPIPaperICommonChainDoubleCover
import EPIBothLoopOrdering
import EPI.MomentPerturb

/-! The 16- and 6-edge loops, both characters and the residual line of degree one. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! An explicit multidegree model on both lifts of an oriented loop. -/
def inner (n k : ℕ) := k*(n+1)-1

theorem inner_succ (n : ℕ) (hk : 0 < k) : inner n k+1 = k*(n+1) :=
  Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos n))

structure Model (n k : ℕ) (L M : ℕ → ℤ) (x y u v w z : ℚ) where
  sc : ℕ → ℤ
  det : ℕ → ℤ
  first : ℕ → ℤ
  second : ℕ → ℤ
  vertical : sc 0=0 ∧ sc (n+1)=0 ∧ det 0=0 ∧ det (n+1)=0
  complement : first+second=stretch n k (change M det)
  scalar : Ends (inner n k) (stretch n k (change L sc)) x y
  first_ends : Ends (inner n k) first u z
  second_ends : Ends (inner n k) second v w

variable {L M : ℕ → ℤ} {x y u v w z : ℚ}

theorem model (hn : 2 ≤ n) (hk : 0 < k) (hi : u.den ∣ k)
    (h : Adjust n L x y) (g : Adjust n M (u+v) (w+z)) (hs : u+z=t) :
    Nonempty (Model n k L M x y u v w z) := by
  have hi' : Indexed (inner n k) u :=
    index_of_dvd (by rw [inner_succ n hk]; exact dvd_mul_of_dvd_left hi _)
  have hm : 2 ≤ inner n k := by
    have hz := Nat.le_mul_of_pos_left (n+1) hk
    have hh := inner_succ n hk
    omega
  obtain ⟨c,h₀,he,hc⟩ := h.base_change hk (inner_succ n hk)
  obtain ⟨d,g₀,ge,gd⟩ := g.base_change hk (inner_succ n hk)
  obtain ⟨a,b,hab,ha,hb,_⟩ := split hm gd hi' hs
  exact ⟨⟨c,d,a,b,⟨h₀,he,g₀,ge⟩,hab,hc,ha,hb⟩⟩

namespace Model

variable (A : Model n k L M x y u v w z)

def degree (N j : ℕ) :=
  col (stretch n k (change L A.sc)) A.first A.second N j

theorem columns (N j : ℕ) (hj : j ≤ N) :
    Ends (inner n k) (A.degree N j) (pole x u v N j) (pole y w z N (N-j)) :=
  A.scalar.column A.first_ends A.second_ends hj

theorem determinant : Ends (inner n k) (stretch n k (change M A.det)) (u+v) (w+z) := by
  rw [← A.complement,add_comm w z]
  exact A.first_ends.add A.second_ends

end Model
end

section
/-! The oriented moments at the seven long and the two short exceptional components. -/
open EPI.Incidence.Coble EPI.Mixed

def along (m : Ten → ℤ) (i : ℕ) := m ⟨(i+1)%10,Nat.mod_lt _ (by decide)⟩

def across (m : Ten → ℤ) (i : ℕ) := m ⟨(i+8)%10,Nat.mod_lt _ (by decide)⟩

def bigLoop (m : Ten → ℤ) := stretch 7 2 (along m)
def smallLoop (m : Ten → ℤ) := stretch 2 2 (across m)

theorem long_moment (m : Ten → ℤ) : right 15 (bigLoop m) = 2 * Slots.long m := by
  rw [bigLoop,(subdivide (n:=7) (r:=15) (k:=2) (by decide) rfl _).2]
  simp only [right,sum_range_succ,range_zero,sum_empty]
  rw [show along m 0 = m 1 from rfl,
    show along m 1 = m 2 from rfl,
    show along m 2 = m 3 from rfl,
    show along m 3 = m 4 from rfl,
    show along m 4 = m 5 from rfl,
    show along m 5 = m 6 from rfl,
    show along m 6 = m 7 from rfl]
  unfold Slots.long
  push_cast
  ring

theorem short_moment (m : Ten → ℤ) : right 5 (smallLoop m) = 2 * Slots.short m := by
  rw [smallLoop,(subdivide (n:=2) (r:=5) (k:=2) (by decide) rfl _).2]
  simp only [right,sum_range_succ,range_zero,sum_empty]
  rw [show across m 0 = m 8 from rfl,
    show across m 1 = m 9 from rfl]
  unfold Slots.short
  push_cast
  ring

theorem long_phase (m : Ten → ℤ) (h : 8 ∣ Slots.long m-4*b) :
    Adjust 15 (bigLoop m) (b/2) (-(b:ℚ)/2) := by
  obtain ⟨q,hq⟩ := h
  apply adjust (t:=0) (b:=q+b) (by decide) (by push_cast; ring)
  rw [long_moment]
  have he := congrArg (Int.cast (R:=ℚ)) hq
  push_cast at he ⊢
  linarith

def theta (m : Ten → ℤ) := (Slots.short m:ℚ)/3

theorem short_phase (m : Ten → ℤ) : Adjust 5 (smallLoop m) (-theta m) (theta m) := by
  apply adjust (t:=0) (b:=0) (by decide) (by push_cast; ring)
  rw [short_moment,theta]
  push_cast
  ring

theorem long_det : Adjust 15 (bigLoop (fun _ => 1)) (1/2) (-1/2) := by
  apply adjust (t:=0) (b:=4) (by decide) (by push_cast; ring)
  rw [long_moment]
  norm_num [Slots.long]

theorem short_det (μ : ℤ) : Adjust 5 (smallLoop (fun _ => 1)) (9-μ) μ := by
  apply adjust (t:=9) (b:=1-μ) (by decide) (by push_cast; ring)
  rw [short_moment]
  norm_num [Slots.short]
end

section
/-! The two original loops admit the prescribed characters for any two rational slopes. -/
open EPI.Incidence.Coble EPI.Mixed

abbrev LongModel (k : ℕ) (m : Ten → ℤ) (b : ℤ) (l : ℚ) :=
  Model 15 k (bigLoop m) (bigLoop (fun _ => 1)) (b/2) (-(b:ℚ)/2)
    ((1/2-l)/2) ((1/2+l)/2) ((-1/2-l)/2) ((-1/2+l)/2)

abbrev ShortModel (k : ℕ) (m : Ten → ℤ) (μ : ℤ) (s : ℚ) :=
  Model 5 k (smallLoop m) (smallLoop (fun _ => 1)) (-theta m) (theta m)
    ((9-μ-1+s)/2) ((9-μ+1-s)/2) ((μ+s)/2) ((μ-s)/2)

theorem characters (m : Ten → ℤ) (h : 8 ∣ Slots.long m-4*b) (μ : ℤ) (l s : ℚ) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (LongModel k m b l) ∧ Nonempty (ShortModel k m μ s) := by
  let u := (1/2-l)/2
  let v := (9-μ-1+s)/2
  have hk := Nat.mul_pos u.den_pos v.den_pos
  refine ⟨u.den*v.den,hk,?_,?_⟩
  · refine model (t:=0) (by decide) hk (dvd_mul_right _ _) (long_phase m h) ?_ (by push_cast;ring)
    rw [show (1/2-l)/2+(1/2+l)/2=1/2 by ring,show (-1/2-l)/2+(-1/2+l)/2=-1/2 by ring]
    exact long_det
  refine model (t:=4) (by decide) hk (dvd_mul_left _ _) (short_phase m) ?_ (by push_cast;ring)
  rw [show (9-μ-1+s)/2+(9-μ+1-s)/2=9-μ by ring,show (μ+s)/2+(μ-s)/2=μ by ring]
  exact short_det μ
end

section
/-! At strict poles the residual degree is precisely one, between the two endpoints. -/
open EPI.Moment

def UnitTwist (n : ℕ) (d : ℕ → ℤ) (a b : ℤ) : Prop :=
  ∃ (c : ℕ → ℤ) (p : ℕ), p < n ∧ c 0=0 ∧ c (n+1)=0 ∧ c 1=a ∧ c n=b ∧
    ∀ i < n, change d c i = dot p i

theorem Ends.unit {x y : ℚ} (h : Ends n d x y)
    (hx : Strict (x:ℝ) a) (hy : Strict (y:ℝ) b) : UnitTwist n d a b := by
  obtain ⟨c,h₀,he,hl,hr,hc⟩ := h.poles
  rw [← Rat.floor_cast (α:=ℝ) x,hx.floor] at hl
  rw [← Rat.floor_cast (α:=ℝ) y,hy.floor] at hr
  refine ⟨c,slot n (left n d),lt_of_le_of_ne (slot_le _ _) ?_,h₀,he,hl,hr,hc⟩
  intro hu
  obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero ((slot_eq _ _).mp hu)
  have hxq : x=q := by
    apply mul_left_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)
    rw [← h.l,hq]
    push_cast
    rfl
  exact hx.not_integer q (by rw [hxq,Rat.cast_intCast])
end

end
end EPI.FastChain
