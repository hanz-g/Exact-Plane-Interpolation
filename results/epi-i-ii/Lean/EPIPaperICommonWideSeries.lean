import EPIPaperICommonWideSelectHalf
import EPI.RotationNominal

/-! An arbitrary short phase, its two Taylor tests and the unrounded index -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology

open EPI.Moment.Line
open EPI.Moment.Rotation.Profile (prefix_iff prefix_card)


section
/-! The short constant may be any real number, with either half-turn lift -/
structure Series where
  a : ℕ
  b : ℕ
  e : ℤ
  ν : ℤ
  ξ : ℝ
  u : Frame

namespace Series

def n (r : Series) := r.a-1
def T (r : Series) := r.u.τ+r.u.ρ
def δ (r : Series) := (r.e:ℝ)+(9-r.u.τ+r.u.σ)*r.n/2
def κ (r : Series) := (r.n:ℝ)/4+r.ν/2
def center (r : Series) (i : ℕ) := (i:ℝ)-r.n/2
def z (r : Series) (i : ℕ) := (r.u.τ+r.u.σ-1)*r.center i
def left (r : Series) (j : Fin 3) (i : ℕ) : ℝ :=
  if j=0 then r.κ+r.z i/2 else if j=1 then -r.κ+r.z i/2 else
    9*(r.n:ℝ)/2-r.ξ+(1-r.u.σ)*r.center i
def last (r : Series) (i : ℕ) : ℝ := r.ξ-r.u.σ*r.center i
def β (r : Series) := Int.fract (r.last r.n)
def P (r : Series) (j : Fin 3) (i : ℕ) := ⌊r.left j i⌋
def R (r : Series) (i : ℕ) := ⌊r.last i⌋
def q (r : Series) (i : ℕ) := ((r.b:ℤ)-⌊r.T*(i+1:ℝ)⌋).toNat

def Nonintegral (r : Series) : Prop :=
  ∀ i, i < r.a → 0 < Int.fract (r.last i) ∧ ∀ j, 0 < Int.fract (r.left j i)

structure Coherent (r : Series) : Prop where
  size : 0 < r.a
  even : 2 ∣ r.a
  physical : r.T*r.u.d = r.T*r.a-r.b
  level : r.u.D = r.δ-1/2-r.u.σ*r.n+r.u.τ*r.u.d
  origin : r.u.c = 1/2-(r.u.τ+r.u.σ-1)*r.n/2
  strict : r.Nonintegral

variable {r : Series} {i : ℕ}

theorem reverse (w : i < r.a) : r.center (r.n-i) = -r.center i := by
  unfold center
  rw [Nat.cast_sub (by unfold n; omega)]
  ring

theorem last_rev (w : i < r.a) :
    r.last (r.n-i) = r.last r.n + r.u.σ*i := by
  unfold last
  rw [reverse w]
  unfold center
  ring

theorem Coherent.long (u : r.Coherent) (i : ℕ) :
    r.P 0 i+r.P 1 i=⌊r.z i+1/2⌋-1 := by
  have p : ∃ k : ℤ, (r.n:ℤ) = 2*k+1 := by
    have := u.size
    have := u.even
    unfold n
    refine ⟨((r.a:ℤ)-2)/2,by omega⟩
  obtain ⟨k,b⟩ := p
  have w := congrArg (fun x : ℤ => (x:ℝ)) b
  push_cast at w
  apply half_spacing (r.z i) r.κ (k:=k+r.ν)
  unfold κ
  push_cast
  linarith only [w]

theorem Coherent.short (u : r.Coherent) (w : i < r.a) :
    r.P 2 i+r.R (r.n-i) = 4*(r.n:ℤ)+i-1 := by
  apply complementary_floors _ (u.strict (r.n-i) (by unfold n; omega)).1
  change 9*(r.n:ℝ)/2-r.ξ+(1-r.u.σ)*r.center i + r.last (r.n-i) = _
  rw [last,reverse w]
  unfold center
  push_cast
  ring

theorem Coherent.real_total (u : r.Coherent) (w : i < r.a) :
    total r.P i+r.R (r.n-i) = ⌊r.z i+1/2⌋+4*(r.n:ℤ)+i-2 := by
  rw [total,Fin.sum_univ_three]
  change r.P 0 i+r.P 1 i+r.P 2 i+r.R (r.n-i)=_
  have := u.long i
  have := u.short w
  omega

end Series
end

section
/-! Exact jet thresholds for a general phase and the full window -/
namespace Series

variable {r : Series} {i : ℕ} {p : ℤ}

def j (r : Series) (p : ℤ) := p+1-r.R r.n

theorem right_iff (w : i < r.a) (p : ℤ) :
    r.R (r.n-i) ≤ p ↔ (i:ℝ) < (r.j p-r.β)/r.u.σ := by
  rw [R,last_rev w,Int.floor_le_iff,lt_div_iff₀ r.u.spos,j,R,β,Int.fract]
  push_cast
  constructor <;> intro h <;> linarith

theorem fraction (w : i < r.a) :
    Int.fract (r.last (r.n-i)) = Int.fract (r.β+r.u.σ*i) := by
  rw [last_rev w,β]
  conv => rhs; arg 1; lhs; unfold Int.fract
  rw [sub_add_eq_add_sub,Int.fract_sub_intCast]

theorem Coherent.rotation (u : r.Coherent) (i : ℕ) :
    Int.fract (r.z i+1/2) = arc r.u.c r.u.ω i := by
  rw [arc,u.origin,Frame.ω,Int.cast_natCast,z,center]
  rw [show (r.u.τ+r.u.σ-1)*((i:ℝ)-r.n/2)+1/2 =
    1/2-(r.u.τ+r.u.σ-1)*r.n/2+(r.u.τ+r.u.σ-2)*i+((i:ℤ):ℝ) by push_cast; ring,
    Int.fract_add_intCast]

theorem Coherent.degree (u : r.Coherent) (w : i < r.a) (p v : ℤ) :
    ((r.e+total r.P i+p+v+1:ℤ):ℝ) =
      r.u.D - 1 + v + (r.j p-r.β)+Int.fract (r.β+r.u.σ*i) -
      r.u.τ*(r.u.d-i) - arc r.u.c r.u.ω i := by
  have h := congrArg (fun j : ℤ => (j:ℝ)) (u.real_total w)
  unfold R at h
  push_cast at h
  rw [← Int.self_sub_fract,← Int.self_sub_fract, fraction w,last_rev w,u.rotation] at h
  have m : (r.j p:ℝ)-r.β = p+1-r.last r.n := by
    rw [j,β,Int.fract,R]
    push_cast
    ring
  rw [u.level,δ,m]
  push_cast
  unfold z center at h
  linarith only [h]

theorem Coherent.capacity (u : r.Coherent) (w : i < r.a) (p v : ℤ) :
    Line.level r.a r.e (total r.P) r.q (r.n-i) ≤ p+v ↔
      r.u.hit (r.u.D-1+v) r.β (r.j p-r.β) i := by
  have g : r.n-i+1=r.a-i := by unfold n; omega
  have l : (↑(r.n-i):ℝ)+1 = (r.a:ℝ)-i := by
    rw [← Nat.cast_sub w.le,← g,Nat.cast_add,Nat.cast_one]
  unfold Line.level EPI.Moment.capacity
  rw [show r.a-1-(r.n-i)=i by unfold n;omega]
  rw [show ((r.q (r.n-i):ℤ)-r.e-total r.P i-1 ≤ p+v) ↔
    (r.q (r.n-i):ℤ) ≤ r.e+total r.P i+p+v+1 by omega,q,floor_compare,l,u.degree w]
  unfold Frame.hit
  push_cast
  have t := u.physical
  unfold T at *
  constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith only [x,y,t]

end Series
end

section
/-! Both counts on the signed axis and dominance even without a half-turn choice -/
namespace Series
variable {r : Series}

def capacityLevel (r : Series) := Line.level r.a r.e (total r.P) r.q

theorem right_segment (r : Series) (p : ℤ) :
    below r.a r.R p = Profile.initial r.a ((r.j p-r.β)/r.u.σ) := by
  ext x
  rcases le_or_gt 0 x with v|v
  · lift x to ℕ using v
    rw [below_nat,prefix_iff,Int.cast_natCast]
    by_cases k : x < r.a
    · rw [show r.a-1 = r.n from rfl, right_iff k]
      simp [k]
    omega
  simp only [below,mem_image,prefix_iff]
  constructor
  · rintro ⟨y,_,rfl⟩
    omega
  · intro w; omega

theorem Coherent.upper_card (u : r.Coherent) (e : r.u.Ends r.a) (p : ℤ) :
    #(below r.a r.R p) ≤ #(below r.a r.capacityLevel (p+1)) := by
  rw [right_segment]
  apply Frame.upper e (Int.fract_nonneg _) (Int.fract_lt_one _)
  intro i h v x
  lift i to ℕ using h
  have k : i < r.a := by omega
  refine below_nat.mpr ⟨k,?_⟩
  exact (u.capacity k p 1).mpr (by simpa [β] using x)

theorem Coherent.sufficient (u : r.Coherent) (e : r.u.Ends r.a) :
    Dominates r.a (Line.level r.a (r.e+1) (total r.P) r.q) r.R := by
  intro p
  have d := u.upper_card e (p-1)
  have w := below_card r.a r.R (p-1)
  have t := below_card r.a r.capacityLevel p
  have h : above (Line.level r.a (r.e+1) (total r.P) r.q) 0 r.a p =
      above r.capacityLevel 0 r.a (p+1) := by
    apply congrArg card
    exact filter_congr fun i _ => by rw [shift_level]; unfold capacityLevel; omega
  rw [sub_add_cancel] at d w
  rw [h]
  omega

theorem Coherent.interlaced (u : r.Coherent) (e : r.u.Ends r.a) (f : r.u.Fewer r.β) :
    Interlaces r.a r.R r.capacityLevel := by
  apply squeeze
  intro p
  refine ⟨?_,u.upper_card e p⟩
  rw [right_segment]
  have z : ∀ i ∈ below r.a r.capacityLevel p,
      r.u.hit (r.u.D-1) r.β (r.j p-r.β) i := by
    rintro i h
    obtain ⟨x,v,rfl⟩ := mem_image.mp h
    have k := mem_range.mp (mem_filter.mp v).1
    simpa using (u.capacity k p 0).mp (by simpa [n,capacityLevel] using (mem_filter.mp v).2)
  have w := f (r.j p) _ z
  have n := prefix_card r.a ((r.j p-r.β)/r.u.σ)
  have := below_card r.a r.capacityLevel p
  omega

end Series
end

section
/-! The enlarged upper range is independent of the short lift -/
namespace Series

variable {r : Series} {i j : ℕ}

theorem T_pos (r : Series) : 0 < r.T := add_pos r.u.pos r.u.rpos

theorem nested (r : Series) : Nested r.a r.q := by
  intro i j h _
  apply Int.toNat_le_toNat
  exact sub_le_sub_left (Int.floor_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.add_le_add_right h 1) r.T_pos.le)) _

theorem monotone (r : Series) (g : i ≤ j) : r.center i ≤ r.center j := by
  unfold center
  gcongr

theorem decreasing (r : Series) : Decreasing r.a r.R := by
  intro i j h _
  exact Int.floor_mono (sub_le_sub_left (mul_le_mul_of_nonneg_left (r.monotone h) r.u.spos.le) _)

theorem increasing (r : Series) (k : Fin 3) (i j : ℕ) (g : i ≤ j) (_ : j < r.a) :
    r.P k i ≤ r.P k j := by
  apply Int.floor_mono
  have w : r.z i ≤ r.z j := mul_le_mul_of_nonneg_left (r.monotone g)
    (by linarith only [r.u.ratio,r.u.spos])
  have t := mul_le_mul_of_nonneg_left (r.monotone g) (show 0 ≤ 1-r.u.σ by
    linarith only [r.u.slope.2])
  unfold left
  split_ifs <;> linarith only [w,t]

def Simultaneous (r : Series) := r.Coherent ∧
  Interlaces r.a r.R (Line.level r.a r.e (total r.P) r.q)

variable {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

def jets (r : Series) (b : Fin 3 → K) (E : ℤ) :=
  taylorJets r.a E (total r.P) r.R (clear r.a r.P b) r.q

theorem Coherent.surjective (h : r.Coherent) (e : r.u.Ends r.a) (v : ∀ i, b i ≠ 0) :
    Function.Surjective (r.jets b (r.e+1)) :=
  (clear_chain v r.increasing).upper r.nested r.decreasing (h.sufficient e)

theorem Simultaneous.tests (h : r.Simultaneous) (v : ∀ i, b i ≠ 0) :
    Function.Injective (r.jets b r.e) ∧ Function.Surjective (r.jets b (r.e+1)) :=
  all_ends v r.increasing r.nested r.decreasing h.2

end Series
end

section
/-! The equality with the unrounded index for the common lift -/
namespace Series

variable {r : Series} {i : ℕ}

theorem Coherent.opposite (u : r.Coherent) (w : i < r.a) :
    r.P 0 i+r.P 1 (r.n-i) = 0-1 := by
  apply complementary_floors _ ((u.strict (r.n-i) (by unfold n; omega)).2 1)
  change r.κ+r.z i/2+(-r.κ+r.z (r.n-i)/2) = _
  rw [z,z,reverse w,Int.cast_zero]
  ring

def cut (r : Series) (i : ℕ) := ⌊r.z i+1/2⌋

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



def index (r : Series) := balance r.a r.R r.capacityLevel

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

end Series
end

end
end EPI.Moment.Rotation.Wide
