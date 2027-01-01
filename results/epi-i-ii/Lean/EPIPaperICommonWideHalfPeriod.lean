import EPIPaperICommonWideUpperCount

/-! The lower count for every phase after half a period, including the endpoint fifteen -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology


section
/-! A missed index in every pair or triple throughout the full rotation range -/
namespace Frame

variable {u : Frame} {i h : ℤ} {s : Finset ℤ} {t : ℝ}

theorem arc_step (p : arc u.c u.ω i ≤ 1/2) :
    arc u.c u.ω (i+1) = arc u.c u.ω i+u.ω := by
  have h : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  have l : Int.fract (arc u.c u.ω i+u.ω) = arc u.c u.ω (i+1) := by
    unfold arc
    rw [Int.fract_fract_add,Int.cast_add,Int.cast_one,mul_add,mul_one,add_assoc]
  rw [← l,Int.fract_eq_self.mpr ⟨by linarith [u.turn.1,u.spos],by linarith [u.turn.2]⟩]

theorem paired (b : t < u.ω) (f : ∀ i ∈ s, h ≤ i → arc u.c u.ω i ≤ t) :
    Holes s h 2 := by
  intro i a
  by_cases v : i ∈ s
  · refine ⟨i+1,by omega,by omega,?_⟩
    intro r
    have p := f _ r (by omega)
    rw [arc_step (u:=u) (by linarith [u.turn.2,f i v a])] at p
    linarith [show 0 ≤ arc u.c u.ω i from Int.fract_nonneg _]
  exact ⟨i,by omega,by omega,v⟩

theorem tripled (b : t ≤ 1/2) (f : ∀ i ∈ s, h ≤ i → arc u.c u.ω i ≤ t) :
    Holes s h 3 := by
  intro i a
  by_contra! k
  have z (j : ℤ) (x : i ≤ j) (y : j < i+3) := (f _ (k j x y) (a.trans x)).trans b
  have p := z i le_rfl (by omega)
  have q := z (i+1) (by omega) (by omega)
  have r := z (i+1+1) (by omega) (by omega)
  linarith only [r,arc_step q,arc_step p,u.turn.1,u.spos,
    show 0 ≤ arc u.c u.ω i from Int.fract_nonneg _]

end Frame
end

section
/-! The endpoint at inverse slope fifteen needs only seven omitted positions -/
namespace Frame

theorem trim_pairs {s : Finset ℤ} {x H v W : ℝ} (p : Inside s x (H+v))
    (l : 15 ≤ v) (w : v/2 ≤ W) (z : Holes s ⌈H⌉ 2)
    (e : H+v-x ≤ W+0.435*v) : (#s:ℤ) ≤ ⌈W⌉ := by
  by_cases m : 16 ≤ v
  · apply p.trim (by linarith) (by decide) z <;> push_cast <;> linarith
  have q : ⌈H+v⌉ ≤ ⌈x⌉ + ⌈W⌉ + 7 := by
    rw [Int.ceil_le]
    push_cast
    linarith only [Int.le_ceil x,Int.le_ceil W,e,not_le.mp m]
  have a : 8 ≤ ⌈W⌉ := by
    have r : (7:ℝ) < ⌈W⌉ := by linarith [Int.le_ceil W]
    have : 7 < ⌈W⌉ := by exact_mod_cast r
    omega
  have b : ⌈H⌉ + 15 ≤ ⌈H+v⌉ := by
    have r := Int.ceil_mono (show H+15 ≤ H+v by linarith)
    simpa using r
  let k := (⌈H+v⌉-⌈x⌉-⌈W⌉).toNat
  have j := card_le_card p.sub
  rw [Int.card_Ico] at j
  by_cases y : ⌈H+v⌉-⌈x⌉ ≤ ⌈W⌉
  · omega
  have f : (k:ℤ) = ⌈H+v⌉-⌈x⌉-⌈W⌉ := by unfold k; omega
  have := blocks (n:=k) p.sub z (by decide) (by omega) (by omega)
  omega

end Frame
end

section
/-! The final wrap of the short-end phase locates every possible lower hit -/
namespace Frame

variable {u : Frame} {x y : ℝ} {i : ℤ}

theorem bound {C β A : ℝ} (g : u.hit C β A i) :
    u.τ*(u.d-i) < C + A + 1 ∧ u.ρ*(i-u.d) < C + A + 1 := by
  have a : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  have b := Int.fract_lt_one (β+u.σ*i)
  constructor <;> linarith only [g.1,g.2,a,b]

theorem around {C β A : ℝ} (g : u.hit C β A i) :
    u.d-(C+A+1)/u.τ < i ∧ (i:ℝ) < u.d+(C+A+1)/u.ρ := by
  constructor
  · rw [sub_lt_comm,lt_div_iff₀ u.pos]
    linarith only [(bound g).1]
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ u.rpos]
  linarith only [(bound g).2]

theorem extra {β A : ℝ} (g : u.hit (u.D-1) β A i) :
    0 < u.D+A := by
  have := bound g
  rcases le_total (i:ℝ) u.d with h|h
  · have t := mul_nonneg u.pos.le (sub_nonneg.mpr h)
    linarith only [t,this.1]
  have t := mul_nonneg u.rpos.le (sub_nonneg.mpr h)
  linarith only [t,this.2]

theorem at_last {C β A : ℝ} (g : u.hit C β A i) :
    arc u.c u.ω i ≤ C - u.ρ*(i-u.U A) + Int.fract (β+u.σ*i) := by
  rw [U,sub_add_eq_sub_sub,mul_sub,mul_div_cancel₀ _ u.rpos.ne']
  linarith only [g.2]

theorem at_first {C β A : ℝ} (g : u.hit C β A i) :
    u.L A-(C+1)/u.τ < i := by
  have f := (around g).1
  rw [L,sub_sub,← add_div]
  rwa [show A+(C+1) = C+A+1 by ring]


variable {u : Frame} {H t A β : ℝ} {i : ℤ}

def Wrap (u : Frame) (β A H t : ℝ) : Prop :=
  (∃ n : ℤ, β+u.σ*H = n) ∧ t = u.D-1-u.ρ*(H-u.U A) ∧ 0 ≤ t ∧ t < u.ρ*u.v

theorem wraps (u : Frame) (β A : ℝ) : ∃ H t, u.Wrap β A H t := by
  let x := u.U A + (u.D-1)/u.ρ
  let n := ⌊β+u.σ*x⌋
  let H := ((n:ℝ)-β)/u.σ
  have q : β+u.σ*H = n := by unfold H; rw [mul_div_cancel₀ _ u.spos.ne']; ring
  have a : H ≤ x := (mul_le_mul_iff_right₀ u.spos).mp (by
    have f : (n:ℝ) ≤ β+u.σ*x := Int.floor_le _
    linarith only [q,f])
  have b : x < H+u.v := (mul_lt_mul_iff_right₀ u.spos).mp (by
    rw [mul_add u.σ H,v,mul_one_div_cancel u.spos.ne']
    have f : β+u.σ*x < n+1 := Int.lt_floor_add_one _
    linarith only [q,f])
  have c : u.ρ*(x-H) = u.D-1-u.ρ*(H-u.U A) := by
    unfold x
    rw [mul_sub,mul_add,mul_div_cancel₀ _ u.rpos.ne']
    ring
  exact ⟨H,_,⟨n,q⟩,c,mul_nonneg u.rpos.le (sub_nonneg.mpr a),
    mul_lt_mul_of_pos_left (by linarith only [b]) u.rpos⟩

theorem wrap_bounds (f : u.Wrap β A H t) (z : u.hit (u.D-1) β A i) :
    (i:ℝ) < H+u.v ∧ (H ≤ (i:ℝ) → arc u.c u.ω i ≤ t) := by
  obtain ⟨⟨n,g⟩,rfl,_,q⟩ := f
  have p := at_last z
  have a : 0 ≤ arc u.c u.ω i := Int.fract_nonneg _
  constructor
  · by_contra! k
    have l : ((n+1:ℤ):ℝ) ≤ β+u.σ*i := by
      have y := mul_le_mul_of_nonneg_left k u.spos.le
      rw [mul_add u.σ H,v,mul_one_div_cancel u.spos.ne'] at y
      push_cast
      linarith only [y,g]
    have m := Int.floor_mono l
    rw [Int.floor_intCast] at m
    have j : (n:ℝ)+1 ≤ ↑⌊β+u.σ*i⌋ := by exact_mod_cast m
    have e := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr k)
    have h : u.σ*u.v=1 := mul_one_div_cancel u.spos.ne'
    unfold Int.fract at p
    linarith only [p,a,q,e,j,g,h]
  intro k
  have m := Int.floor_mono (show (n:ℝ) ≤ β+u.σ*i by
    rw [← g]; exact add_le_add_right (mul_le_mul_of_nonneg_left k u.spos.le) _)
  rw [Int.floor_intCast] at m
  have j : (n:ℝ) ≤ ↑⌊β+u.σ*i⌋ := by exact_mod_cast m
  have e := mul_nonneg (sub_nonneg.mpr u.steep.le) (sub_nonneg.mpr k)
  unfold Int.fract at p
  linarith only [p,e,j,g]

end Frame
end

section
/-! Exact excess length from the harmonic relation and the perturbed angular bounds -/
namespace Frame

def γ (u : Frame) := u.σ/u.ρ

theorem ratio_bound (u : Frame) : u.σ/u.τ ≤ 0.0282 := by
  rw [div_le_iff₀ u.pos]
  linarith only [u.slope.2,u.ratio]

theorem speed (u : Frame) : 0.97 ≤ u.γ := by
  have h := congrArg (u.σ * ·) u.harmonic
  rw [mul_add,mul_one_div_cancel u.spos.ne',mul_one_div,mul_one_div] at h
  unfold γ
  linarith only [u.ratio_bound,h]

variable {u : Frame} {H t A β : ℝ}

theorem Common.margin (c : u.Common) : u.D + u.σ/u.τ ≤ 0.435 := by
  unfold Common at c
  linarith only [c,u.ratio_bound,u.slope.2]

theorem Common.small (c : u.Common) : u.D ≤ 0.4068 := by
  unfold Common at c
  linarith only [c,u.slope.2]

theorem wrap_length (f : u.Wrap β A H t) :
    H+u.v-(u.L A-u.D/u.τ) = A/u.σ+(u.D+u.σ/u.τ-u.γ*t)*u.v := by
  have p : u.v*u.σ = 1 := one_div_mul_cancel u.spos.ne'
  have q : u.v*u.σ/u.τ = 1/u.τ := by rw [p]
  have b : u.γ*u.v = 1/u.ρ := by
    rw [γ,v]
    have := u.rpos
    have := u.spos
    field_simp
  have l : u.v = 1/u.τ+1/u.ρ := u.harmonic
  rw [← u.basic_width A,f.2.1]
  have z : u.ρ*(u.γ*u.v)=1 := by rw [b,mul_one_div_cancel u.rpos.ne']
  linear_combination -q + (1-u.D)*l + (u.D-1)*b + (u.U A-H)*z

end Frame
end

section
/-! A lower count from any phase once the level is at least half a period -/
namespace Frame

variable {u : Frame} {A β : ℝ} {s : Finset ℤ}

theorem regular (c : u.Common) (f : ∀ i ∈ s, u.hit (u.D-1) β A i) (b : 1/2 ≤ A) :
    (#s:ℤ) ≤ ⌈A/u.σ⌉ := by
  obtain ⟨H,t,g⟩ := u.wraps β A
  have x : Inside s (u.L A-u.D/u.τ) (H+u.v) := by
    intro i w
    have h := at_first (f i w)
    rw [sub_add_cancel] at h
    exact ⟨h.le,(wrap_bounds g (f i w)).1⟩
  have y : ∀ i ∈ s, ⌈H⌉ ≤ i → arc u.c u.ω i ≤ t :=
    fun i w e => (wrap_bounds g (f i w)).2 (Int.ceil_le.mp e)
  have p : u.v/2 ≤ A/u.σ := by
    rw [v,div_right_comm]
    exact div_le_div_of_nonneg_right b u.spos.le
  have v := u.long
  have z := wrap_length g
  have a := u.speed
  rcases lt_or_ge t u.ω with l|l
  · apply trim_pairs x v p (paired l y)
    rw [z]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by linarith only [c.margin,mul_nonneg (show 0 ≤ u.γ by linarith) g.2.2.1])
      (by linarith)) _
  rcases lt_or_ge t (1/2) with k|k
  · have j := mul_le_mul a (u.turn.1.trans l) (by linarith [u.spos]) (by linarith)
    have q : u.D+u.σ/u.τ-u.γ*t ≤ 0.02 := by
      unfold Common at c
      linarith only [c,j,u.ratio_bound,u.slope.2]
    have r := mul_le_mul_of_nonneg_right q (show 0 ≤ u.v by linarith)
    apply x.trim (by linarith) (by decide) (tripled k.le y) <;>
      push_cast <;> linarith only [z,p,r,v]
  have j := mul_le_mul a k (by norm_num) (by linarith)
  apply x.short (by linarith)
  rw [z]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [c.margin,j]) (by linarith))

end Frame
end

end
end EPI.Moment.Rotation.Wide
