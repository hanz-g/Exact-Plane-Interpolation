import EPIPaperICommonWideEffectiveCount
import EPI.RotationMerge
import EPI.RotationInterlace

/-! The full rotation block, angular congruence and clipped interior count -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology


section
/-! Numerical hypotheses for rotation counting over the full parameter window -/
/-- Bounds for the upper count.  The lower count additionally uses `Common`. -/
structure Frame where
  τ : ℝ
  σ : ℝ
  ρ : ℝ
  d : ℝ
  D : ℝ
  c : ℝ
  ratio : 2.37 ≤ τ
  slope : 0 < σ ∧ σ ≤ 1/15
  steep : σ < ρ
  harmonic : 1/σ = 1/τ + 1/ρ
  cap : τ + σ - 2 < 17/36
  level : 0.24 + σ ≤ D ∧ D ≤ 0.40001 + σ

namespace Frame

variable (u : Frame)

def Common := u.D ≤ 0.34001 + u.σ
def ω := u.τ + u.σ - 2
def v := 1/u.σ
def L (A : ℝ) := u.d-A/u.τ
def U (A : ℝ) := u.d+A/u.ρ

def hit (C β A : ℝ) (i : ℤ) : Prop :=
  arc u.c u.ω i ≤ C + A + Int.fract (β + u.σ*i) - u.τ*(u.d-i) ∧
  arc u.c u.ω i ≤ C + A + Int.fract (β + u.σ*i) - u.ρ*(i-u.d)

theorem pos : 0 < u.τ := by linarith only [u.ratio]
theorem spos : 0 < u.σ := u.slope.1
theorem rpos : 0 < u.ρ := u.spos.trans u.steep
theorem turn : 0.37+u.σ ≤ u.ω ∧ u.ω < 17/36 :=
  ⟨by unfold ω; linarith only [u.ratio],u.cap⟩
theorem long : 15 ≤ u.v := by
  rw [v,le_div_iff₀ u.spos]
  linarith only [u.slope.2]
theorem wide : 1/u.τ ≤ 0.44 := by
  rw [div_le_iff₀ u.pos]
  linarith only [u.ratio]
theorem basic_width (A : ℝ) : u.U A - u.L A = A/u.σ := by
  have p := congrArg (A * ·) u.harmonic
  rw [mul_add,mul_one_div,mul_one_div,mul_one_div] at p
  unfold U L
  linarith only [p]
theorem cancel : u.σ * u.v = 1 := mul_one_div_cancel u.spos.ne'

end Frame
end

section
/-! The two nearest block lengths pay for the rounding of the interval endpoints -/
namespace Frame

theorem estimate {u : Frame} {m : ℕ} (a : 15 ≤ m) (b : u.v ≤ (m:ℝ)+1)
    (c t : ℝ) (r : t ≤ 1) :
    m*(t-0.24)+1/u.τ ≤ (hits m c u.ω t:ℝ) := by
  have p : 1/((m:ℝ)+1) ≤ u.σ := by
    rw [div_le_iff₀ (by positivity)]
    exact (div_le_iff₀ u.spos).mp b |>.trans_eq (mul_comm _ _)
  exact (add_le_add_right u.wide _).trans
    (effective_rotation a ((add_le_add_right p _).trans u.turn.1) u.turn.2.le c t r)

theorem length_choice (u : Frame) (H : ℝ) {t : ℝ} (r : t ≤ 1) :
    ∃ k : ℕ, 15 ≤ k ∧ u.v ≤ (k:ℝ)+1 ∧ ⌈H⌉+k ≤ ⌈H+u.v⌉ ∧
      u.v*(t-0.24) ≤ k*(t-0.24)+(⌈H⌉:ℝ)-H := by
  let m := ⌊u.v⌋₊
  have a : 15 ≤ m := Nat.le_floor (by push_cast; exact u.long)
  have l : (m:ℝ) ≤ u.v := Nat.floor_le (by linarith only [u.long])
  have s : u.v < m+1 := Nat.lt_floor_add_one _
  have z : ⌈H⌉+m ≤ ⌈H+u.v⌉ := by
    rw [← Int.ceil_add_natCast]
    exact Int.ceil_mono (by linarith)
  have h := Int.le_ceil H
  by_cases q : t ≤ 0.24
  · exact ⟨m,a,s.le,z,by nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr l),h]⟩
  by_cases i : (⌈H⌉:ℝ)+m < H+u.v
  · refine ⟨m+1,by omega,?_,?_,?_⟩
    · push_cast; linarith
    · have w : ⌈H⌉+m < ⌈H+u.v⌉ := by rw [Int.lt_ceil,Int.cast_add,Int.cast_natCast]; exact i
      omega
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr (lt_of_not_ge q).le) (sub_nonneg.mpr s.le),h]
  have y := mul_le_mul_of_nonneg_right (show t-0.24 ≤ 1 by linarith) (sub_nonneg.mpr l)
  refine ⟨m,a,s.le,z,?_⟩
  linarith only [y,le_of_not_gt i]


variable {u : Frame} {s : Finset ℤ} {H X θ A : ℝ}

theorem weighted (r : θ ≤ 1)
    (d : H-X = A/u.σ + (u.D-θ)*u.v - 1/u.τ)
    (g : ∀ i : ℤ, X ≤ i → (i:ℝ) < H+u.v →
        (H ≤ i → arc u.c u.ω i ≤ θ) → i ∈ s) :
    ⌈A/u.σ⌉ ≤ (#s:ℤ) := by
  obtain ⟨k,l,b,v,t⟩ := u.length_choice H r
  have a := u.long
  have x := count_block (by linarith only [a]) v g
  have y := estimate (u:=u) l b (u.c+u.ω*⌈H⌉) θ r
  have q : (⌈H⌉:ℝ)-⌈X⌉+(hits k (u.c+u.ω*⌈H⌉) u.ω θ:ℝ) ≤ (#s:ℝ) := by
    have w := Int.cast_le (R:=ℝ) |>.mpr x
    push_cast at w
    exact w
  have z := mul_le_mul_of_nonneg_right u.level.1 (show 0 ≤ u.v by linarith only [a])
  have p : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
  rw [Int.ceil_le, Int.cast_natCast]
  linarith only [a,d,y,t,q,z,p,Int.ceil_lt_add_one X]

end Frame
end

section
/-! The left threshold is an integer translate of the angular coordinate -/
namespace Frame

def left (u : Frame) (j : ℤ) := u.D+j-u.τ*u.d
def endBonus (u : Frame) (a : ℕ) := u.ρ*u.d + (u.σ-u.ρ)*a
def excess (u : Frame) (a : ℕ) := u.τ*u.d + u.ρ*u.d - u.ρ*a

structure Ends (u : Frame) (a : ℕ) : Prop where
  first : Int.fract (u.D-u.τ*u.d) = Int.fract u.c
  lower : 0 ≤ u.endBonus a
  drift : u.excess a ≤ 0.00001
  residue : ∃ z : ℤ, u.D-u.τ*u.d+(u.D+u.endBonus a)-u.ω = z

variable {u : Frame} {β : ℝ} {i j : ℤ} {a : ℕ}

theorem left_test (e : u.Ends a) (h : 0 ≤
    u.D+(j-β)+Int.fract (β+u.σ*i)-u.τ*(u.d-i)) :
    arc u.c u.ω i ≤ u.D+(j-β)+Int.fract (β+u.σ*i)-u.τ*(u.d-i) := by
  have r := Int.cast_nonneg (R:=ℝ) (Int.floor_nonneg.mpr h)
  have k : Int.fract (u.D+(j-β)+Int.fract (β+u.σ*i)-u.τ*(u.d-i)) = arc u.c u.ω i := by
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp e.first
    apply Int.fract_eq_fract.mpr
    refine ⟨z+j+2*i-⌊β+u.σ*i⌋,?_⟩
    unfold Int.fract ω
    push_cast
    linarith only [hz]
  rw [← k,Int.fract]
  linarith only [r]

theorem left_positive (e : u.Ends a) (h : β - u.τ ≤ u.left j) (v : 1 ≤ (i:ℝ)) :
    arc u.c u.ω i ≤ u.D+(j-β)+Int.fract (β+u.σ*i)-u.τ*(u.d-i) := by
  apply left_test e
  unfold left at h
  linarith only [h,Int.fract_nonneg (β+u.σ*i),mul_le_mul_of_nonneg_left v u.pos.le]

end Frame
end

section
/-! A complete and a partial interval with only one endpoint payment -/
namespace Frame

def X (u : Frame) (A : ℝ) := u.L A-u.D/u.τ
def Y (u : Frame) (A : ℝ) := u.U A+(u.D+1)/u.ρ

variable {u : Frame} {β A H θ : ℝ} {k i : ℤ}

theorem choose (u : Frame) (β A : ℝ) :
    ∃ (H θ : ℝ) (k : ℤ), 0 ≤ θ ∧ θ < 1 ∧ β+u.σ*H = k ∧ H = u.Y A-(1+θ)*u.v := by
  let x := β+u.σ*(u.Y A-u.v)
  refine ⟨u.Y A-(1+Int.fract x)*u.v,Int.fract x,⌊x⌋,
    Int.fract_nonneg _,Int.fract_lt_one _,?_,rfl⟩
  have t := Int.fract_add_floor x
  have h : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
  calc
    _ = x-Int.fract x := by
      conv => rhs; lhs; unfold x
      linear_combination -Int.fract x*h
    _ = _ := by linarith only [t]

theorem width_eq (g : H = u.Y A-(1+θ)*u.v) :
    H-u.X A = A/u.σ+(u.D-θ)*u.v-1/u.τ := by
  rw [g,X,Y,← u.basic_width A]
  have p : u.v = 1/u.τ+1/u.ρ := u.harmonic
  linear_combination -(1+u.D)*p

theorem full_left {a : ℕ} (e : u.Ends a) {j : ℤ} (x : u.X (j-β) ≤ i) :
    arc u.c u.ω i ≤ u.D+(j-β)+Int.fract (β+u.σ*i)-u.τ*(u.d-i) := by
  apply left_test e
  unfold X L at x
  have h := mul_le_mul_of_nonneg_left x u.pos.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ u.pos.ne',mul_div_cancel₀ _ u.pos.ne'] at h
  linarith only [h,Int.fract_nonneg (β+u.σ*i)]

theorem full_right (b : β+u.σ*H = k) (g : H = u.Y A-(1+θ)*u.v)
    (z : 0 ≤ θ) (y : (i:ℝ) < H+u.v) (t : H ≤ i → arc u.c u.ω i ≤ θ) :
    arc u.c u.ω i ≤ u.D+A+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) := by
  have v : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
  have p : u.ρ*(u.Y A-u.d) = A+u.D+1 := by
    rw [Y,U,show u.d+A/u.ρ+(u.D+1)/u.ρ-u.d = (A+u.D+1)/u.ρ by
      rw [add_assoc A,add_div]; ring,mul_div_cancel₀ _ u.rpos.ne']
  have r : u.D+A+Int.fract (β+u.σ*i)-u.ρ*(i-u.d) =
      θ*(u.ρ*u.v)+(u.ρ-u.σ)*(H+u.v-i)+((k:ℝ)-⌊β+u.σ*i⌋) := by
    unfold Int.fract
    linear_combination -p + b + (-u.ρ)*g + v
  have a' := mul_le_mul_of_nonneg_left (show 1 ≤ u.ρ*u.v by
    rw [← v]
    exact mul_le_mul_of_nonneg_right u.steep.le (by linarith only [u.long])) z
  have l := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr y.le)
  rw [r]
  rcases le_or_gt H (i:ℝ) with a|a
  · have e := mul_lt_mul_of_pos_left y u.spos
    have m : β+u.σ*i < ↑(k+1:ℤ) := by push_cast; linarith only [e,v,b]
    have w := Int.floor_lt.mpr m
    have q : (↑⌊β+u.σ*i⌋:ℝ) ≤ k := by exact_mod_cast (show ⌊β+u.σ*i⌋ ≤ k by omega)
    linarith only [l,q,t a,a']
  have m : β+u.σ*i < k := by linarith only [mul_lt_mul_of_pos_left a u.spos,b]
  have w := Int.floor_lt.mpr m
  have q : (↑⌊β+u.σ*i⌋:ℝ)+1 ≤ k := by exact_mod_cast (show ⌊β+u.σ*i⌋+1 ≤ k by omega)
  have j : arc u.c u.ω i < 1 := Int.fract_lt_one _
  linarith only [l,q,z,j,a']

end Frame
end

section
/-! The fourth pole count on the interior of the finite index range -/
namespace Frame

open EPI.Moment.Rotation.Profile (initial prefix_iff prefix_card)

variable {u : Frame} {s : Finset ℤ} {β : ℝ} {j : ℤ} {a : ℕ}

def Covers (u : Frame) (a : ℕ) (β A : ℝ) (s : Finset ℤ) :=
  ∀ i : ℤ, 0 ≤ i → i < (a:ℤ) → u.hit u.D β A i → i ∈ s

theorem interior (e : u.Ends a) (p : 0 ≤ u.X (j-β)) (q : u.Y (j-β) ≤ a)
    (z : u.Covers a β (j-β) s) : ⌈(j-β)/u.σ⌉ ≤ (#s:ℤ) := by
  obtain ⟨H,θ,k,x,y,b,g⟩ := u.choose β (j-β)
  have v : H+u.v ≤ a := by
    rw [g]
    have h := mul_nonneg x (show 0 ≤ u.v by linarith only [u.long])
    linarith only [q,h]
  apply weighted y.le (width_eq g)
  intro i l h t
  exact z i (by exact_mod_cast (p.trans l)) (by exact_mod_cast h.trans_le v)
    ⟨full_left e l,full_right b g x h t⟩

theorem interior_count (e : u.Ends a) (p : 0 ≤ u.X (j-β)) (q : u.Y (j-β) ≤ a)
    (z : u.Covers a β (j-β) s) : #(Profile.initial a ((j-β)/u.σ)) ≤ #s := by
  have := interior e p q z
  have := prefix_card a ((j-β)/u.σ)
  omega

end Frame
end

section
/-! A full additional period always contains a pass -/
namespace Frame

variable {u : Frame}

theorem period_pass (u : Frame) (H : ℝ) :
    ∃ i : ℤ, H ≤ i ∧ (i:ℝ) < H + u.v ∧ arc u.c u.ω i ≤ u.D := by
  let m := ⌊u.v⌋₊
  have a : 15 ≤ m := Nat.le_floor (by push_cast; exact u.long)
  have l : (m:ℝ) ≤ u.v := Nat.floor_le (by linarith only [u.long])
  have b : u.v ≤ m+1 := (Nat.lt_floor_add_one _).le
  have w := estimate (u:=u) a b (u.c+u.ω*⌈H⌉) u.D
    (by linarith only [u.level.2,u.slope.2])
  have v := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
    (show 0 ≤ u.D-0.24 by linarith only [u.level.1,u.spos])
  have p : 0 < (hits m (u.c+u.ω*⌈H⌉) u.ω u.D:ℝ) := by linarith [u.wide,one_div_pos.mpr u.pos]
  obtain ⟨n,t⟩ := card_pos.mp (show 0 < hits m (u.c+u.ω*⌈H⌉) u.ω u.D by exact_mod_cast p)
  obtain ⟨k,g⟩ := mem_filter.mp t
  have e : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp k)
  refine ⟨⌈H⌉+n,?_,?_,?_⟩
  · push_cast; linarith [Int.le_ceil H, Nat.cast_nonneg (α:=ℝ) n]
  · push_cast; linarith [Int.ceil_lt_add_one H]
  unfold arc
  rw [Int.cast_add,Int.cast_natCast,mul_add,← add_assoc]
  exact g

end Frame
end

section
/-! A terminal interval of length three suffices once the arc reaches the step -/
namespace Frame

theorem no_wrap {c w : ℝ} {i : ℤ} (v₀ : 0 < w) (p : w < arc c w (i+1)) :
    arc c w (i+1) = arc c w i + w := by
  have u := Int.fract_lt_one (c+w*i)
  have l : 0 ≤ arc c w i := Int.fract_nonneg _
  have h : Int.fract (arc c w i + w) = arc c w (i+1) := by
    unfold arc
    rw [Int.fract_fract_add,Int.cast_add,Int.cast_one,mul_add,mul_one,add_assoc]
  have v : arc c w i + w < 1 := by
    by_contra! b
    have d : (1:ℝ) ≤ ↑⌊arc c w i + w⌋ := by
      exact_mod_cast Int.le_floor.mpr (by simpa using b : ((1:ℤ):ℝ) ≤ arc c w i + w)
    rw [← h,Int.fract] at p
    change arc c w i < 1 at u
    linarith
  rw [← h]
  exact Int.fract_eq_self.mpr ⟨by linarith,v⟩

theorem three_pass (u : Frame) (H : ℝ) :
    ∃ i : ℤ, H ≤ i ∧ (i:ℝ) < H + 3 ∧ arc u.c u.ω i ≤ u.ω := by
  by_contra! h
  let i := ⌈H⌉
  have a : H ≤ i := Int.le_ceil _
  have b : (i:ℝ) < H+1 := Int.ceil_lt_add_one _
  have p := h i a (by linarith)
  have q := no_wrap (by linarith [u.turn.1,u.spos] : 0 < u.ω) (h (i+1) (by push_cast; linarith) (by push_cast; linarith))
  have r := no_wrap (by linarith [u.turn.1,u.spos] : 0 < u.ω) (h (i+1+1) (by push_cast; linarith) (by push_cast; linarith))
  have s : arc u.c u.ω (i+1+1) < 1 := Int.fract_lt_one _
  linarith only [p,q,r,s,u.turn.1,u.spos]

end Frame
end

end
end EPI.Moment.Rotation.Wide
