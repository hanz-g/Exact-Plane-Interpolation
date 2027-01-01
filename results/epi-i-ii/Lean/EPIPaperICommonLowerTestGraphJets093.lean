import EPIPaperICommonLowerTestPairedLevels093

/-! I, §7.2. The lower Taylor test at the prescribed graph and arbitrary phases. -/

namespace EPI.Moment.Rotation.LowerTest
noncomputable section
set_option autoImplicit false
open Finset EPI.Moment.Line

section
/-! The pole and jet data on the full graph in §7. -/
/-- Real slopes, with no restriction on the constant term of the fourth pole.
F denotes the original slope T_z. -/
structure Data where
  n : ℕ
  b : ℕ
  e : ℤ
  ν : ℤ
  ξ : ℝ
  F : ℝ
  τ : ℝ
  σ : ℝ

namespace Data

def a (r : Data) := r.n+1
def δ (r : Data) := (r.e:ℝ)+(9-(r.τ-r.σ))*r.n/2
def κ (r : Data) := (r.n:ℝ)/4+r.ν/2
def center (r : Data) (i : ℕ) := (i:ℝ)-r.n/2
def z (r : Data) (i : ℕ) := (r.τ+r.σ-1)*r.center i
def third (r : Data) (i : ℕ) := 9*(r.n:ℝ)/2-r.ξ+(1-r.σ)*r.center i
def left (r : Data) (j : Fin 3) (i : ℕ) : ℝ :=
  if j=0 then r.κ+r.z i/2 else if j=1 then -r.κ+r.z i/2 else r.third i
def last (r : Data) (i : ℕ) : ℝ := r.ξ-r.σ*r.center i
def β (r : Data) := Int.fract (r.last r.n)
def P (r : Data) (j : Fin 3) (i : ℕ) := ⌊r.left j i⌋
def R (r : Data) (i : ℕ) := ⌊r.last i⌋
def q (r : Data) (i : ℕ) := ((r.b:ℤ)-⌊r.F*(i+1:ℝ)⌋).toNat
def T (r : Data) := level r.a r.e (total r.P) r.q
def B (r : Data) := r.τ+r.σ-2
def S (r : Data) := r.τ*r.n-r.b+r.F+(r.F/r.τ)*r.δ-1/2
def y (r : Data) (p : ℤ) := (p:ℝ)-r.last r.n
def D (r : Data) (p : ℤ) := r.δ+(r.τ-r.σ)*r.n+r.y p-1/2

structure Valid (r : Data) : Prop where
  odd : Odd r.n
  long : 1 ≤ r.τ
  short : 0 < r.σ
  tilt : r.σ ≤ 1
  less : r.σ < r.τ
  graph : (r.τ-r.σ)*r.F = r.τ^2
  half : r.S+r.σ < 1/2
  gap : r.S < r.B
  step : r.B ≤ 1/2

variable {r : Data} {i j : ℕ}

theorem Valid.F_pos (g : r.Valid) : 0 < r.F := by
  have p := g.short.trans g.less
  exact pos_of_mul_pos_right (g.graph.symm ▸ sq_pos_of_pos p) (sub_nonneg.mpr g.less.le)

theorem Valid.nested (g : r.Valid) : Nested r.a r.q := by
  intro i j h _
  apply Int.toNat_le_toNat
  exact sub_le_sub_left (Int.floor_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.add_le_add_right h 1) g.F_pos.le)) _

theorem monotone (r : Data) (g : i ≤ j) : r.center i ≤ r.center j := by
  unfold center
  gcongr

theorem Valid.decreasing (g : r.Valid) : Decreasing r.a r.R := by
  intro i j h _
  exact Int.floor_mono (sub_le_sub_left (mul_le_mul_of_nonneg_left (r.monotone h) g.short.le) _)

theorem Valid.increasing (g : r.Valid) (k : Fin 3) (i j : ℕ) (h : i ≤ j) (_ : j < r.a) :
    r.P k i ≤ r.P k j := by
  apply Int.floor_mono
  have w : r.z i ≤ r.z j := mul_le_mul_of_nonneg_left (r.monotone h)
    (by linarith only [g.long,g.short])
  have t := mul_le_mul_of_nonneg_left (r.monotone h) (sub_nonneg.mpr g.tilt)
  unfold left third
  split_ifs <;> linarith only [w,t]

end Data
end

section
/-! The two remaining fractional parts on a reversed row. -/
namespace Data

variable {r : Data} {i : ℕ} {p : ℤ}

theorem Valid.spacing (g : r.Valid) (j : ℕ) :
    r.P 0 j+r.P 1 j = ⌊r.z j+1/2⌋-1 := by
  obtain ⟨k,b⟩ := g.odd
  have w := congrArg (fun x : ℕ => (x:ℝ)) b
  push_cast at w
  apply half_spacing (r.z j) r.κ (k:=(k:ℤ)+r.ν)
  unfold κ
  push_cast
  linarith only [w]

theorem right (h : i ≤ r.n) (b : p ≤ r.R (r.n-i)) : r.y p ≤ r.σ*i := by
  have q := (Int.le_floor.mp b)
  unfold y last
  unfold last center at q
  unfold center
  rw [Nat.cast_sub h] at q
  linarith only [q]

/-- There are only two fractional losses after combining the half-spaced
pair. Their steps are −B and σ modulo integers. -/
theorem Valid.identity (g : r.Valid) (h : i ≤ r.n) (p : ℤ) :
    ((r.e+total r.P (r.n-i)+p:ℤ):ℝ) =
    r.D p-r.τ*i-Int.fract (r.z r.n+1/2-r.B*i)-Int.fract (r.third r.n+r.σ*i) := by
  have a : Int.fract (r.z r.n+1/2-r.B*i) = Int.fract (r.z (r.n-i)+1/2) := by
    rw [show r.z (r.n-i)+1/2=r.z r.n+1/2-r.B*i-((i:ℤ):ℝ) by
      unfold z center B
      rw [Nat.cast_sub h,Int.cast_natCast]
      ring,Int.fract_sub_intCast]
  have b : Int.fract (r.third r.n+r.σ*i) = Int.fract (r.third (r.n-i)) := by
    rw [show r.third (r.n-i)=r.third r.n+r.σ*i-((i:ℤ):ℝ) by
      unfold third center
      rw [Nat.cast_sub h,Int.cast_natCast]
      ring,Int.fract_sub_intCast]
  rw [a,b,total,Fin.sum_univ_three,g.spacing]
  change ((r.e+(⌊r.z (r.n-i)+1/2⌋-1+⌊r.third (r.n-i)⌋)+p:ℤ):ℝ) = _
  push_cast
  unfold Int.fract D δ y z third last center
  rw [Nat.cast_sub h]
  ring

end Data
end

section
/-! The assertion at high levels and the injectivity test on the normalization. -/
namespace Data

variable {r : Data} {i : ℕ} {p : ℤ}

theorem Valid.bounds (g : r.Valid) (h : i ≤ r.n) (t : r.T i < p) :
    Int.fract (r.z r.n+1/2-r.B*i)+Int.fract (r.third r.n+r.σ*i) ≤
      r.D p+(r.F-r.τ)*i+(r.F-r.b) ∧ 0 ≤ r.D p-r.τ*i := by
  have w : (r.q i:ℤ) ≤ r.e+total r.P (r.n-i)+p := by
    unfold T level capacity a at t
    rw [Nat.add_sub_cancel] at t
    change (r.q i:ℤ)-r.e-total r.P (r.n-i)-1 < p at t
    omega
  have u : (r.q i:ℝ) ≤ ((r.e+total r.P (r.n-i)+p:ℤ):ℝ) := by exact_mod_cast w
  rw [g.identity h] at u
  have k : (r.b:ℤ)-⌊r.F*(i+1:ℝ)⌋ ≤ r.q i := Int.self_le_toNat _
  have m : ((r.b:ℤ):ℝ)-⌊r.F*(i+1:ℝ)⌋ ≤ r.q i := by exact_mod_cast k
  rw [Int.cast_natCast] at m
  exact ⟨by linarith only [u,m,Int.floor_le (r.F*(i+1:ℝ))],
    by linarith only [u,Nat.cast_nonneg (α:=ℝ) (r.q i),
      Int.fract_nonneg (r.z r.n+1/2-r.B*i),Int.fract_nonneg (r.third r.n+r.σ*i)]⟩

theorem Valid.cancellation (g : r.Valid) (p : ℤ) :
    (r.τ-r.σ)*(r.S-(r.F-r.b)) = r.τ*(r.D p-r.y p)+r.σ/2 := by
  have hp := g.short.trans g.less
  have z : (r.τ-r.σ)*(r.F/r.τ)=r.τ := by
    rw [← mul_div_assoc,g.graph,sq,mul_div_cancel_right₀ _ hp.ne']
  unfold S D
  linarith only [congrArg (fun x => x*r.δ) z]

theorem Valid.count (g : r.Valid) (v : -r.S ≤ r.y p → 1/2 ≤ r.y p) :
    above r.R 0 r.a p ≤ above r.T 0 r.a p :=
  compare g.decreasing (fun _ => right) (fun _ => g.bounds)
    g.less g.short g.graph (g.cancellation p) g.half g.gap g.step v

theorem Valid.high (g : r.Valid) (h : 1/2 ≤ r.y p) :
    above r.R 0 r.a p ≤ above r.T 0 r.a p := g.count fun _ => h

theorem Valid.dominates (g : r.Valid) (b : 0.49 < r.β) (c : r.β < 1/2)
    (s : r.S < 0.434) : Dominates r.a r.R r.T := by
  intro p
  exact g.count fun h => eliminate p b c ((neg_lt_neg s).trans_le h)

variable {K : Type*} [Field K] [CharZero K] {v : Fin 3 → K}

def jets (r : Data) (v : Fin 3 → K) :=
  taylorJets r.a r.e (total r.P) r.R (clear r.a r.P v) r.q

theorem Valid.injective (g : r.Valid) (b : 0.49 < r.β) (c : r.β < 1/2)
    (s : r.S < 0.434) (j : ∀ i, v i ≠ 0) : Function.Injective (r.jets v) :=
  (clear_chain j g.increasing).lower g.nested g.decreasing (g.dominates b c s)

end Data
end

end
end EPI.Moment.Rotation.LowerTest
