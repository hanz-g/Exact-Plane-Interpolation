import EPI.RotationFloors

/-! Homogeneous degree n on the normalization with long scalar twist ν/2 and short determinant lifts 9−μ and μ. The integer capacity calculation is independent of the long scalar twist. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment.Line

structure Family where
  a : ℕ
  b : ℕ
  e : ℤ
  ν : ℤ
  μ : ℤ
  u : Profile

namespace Family

def n (r : Family) := r.a-1
def T (r : Family) := r.u.τ+r.u.ρ
def δ (r : Family) := (r.e:ℝ)+(9-r.u.τ+r.u.σ)*r.n/2
def κ (r : Family) := (r.n:ℝ)/4+r.ν/2
def center (r : Family) (i : ℕ) := (i:ℝ)-r.n/2
def z (r : Family) (i : ℕ) := (r.u.τ+r.u.σ-1)*r.center i
def left (r : Family) (j : Fin 3) (i : ℕ) : ℝ :=
  if j=0 then r.κ+r.z i/2 else if j=1 then -r.κ+r.z i/2 else
    (9-(r.μ:ℝ))*r.n/2+(1-r.u.σ)*r.center i
def last (r : Family) (i : ℕ) : ℝ := (r.μ:ℝ)*r.n/2-r.u.σ*r.center i
def β (r : Family) := Int.fract (r.last r.n)
def P (r : Family) (j : Fin 3) (i : ℕ) := ⌊r.left j i⌋
def R (r : Family) (i : ℕ) := ⌊r.last i⌋
def q (r : Family) (i : ℕ) := ((r.b:ℤ)-⌊r.T*(i+1:ℝ)⌋).toNat

def Nonintegral (r : Family) : Prop :=
  ∀ i, i < r.a → 0 < Int.fract (r.last i) ∧ ∀ j, 0 < Int.fract (r.left j i)

structure Coherent (r : Family) : Prop where
  size : 0 < r.a
  even : 2 ∣ r.a
  physical : r.T*r.u.d = r.T*r.a-r.b
  turn : r.u.ω = r.u.τ+r.u.σ-2
  level : r.u.D = r.δ-1/2-r.u.σ*r.n+r.u.τ*r.u.d
  origin : r.u.c = 1/2-(r.u.τ+r.u.σ-1)*r.n/2
  strict : r.Nonintegral

variable {r : Family} {i : ℕ}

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
  change (9-(r.μ:ℝ))*r.n/2+(1-r.u.σ)*r.center i + r.last (r.n-i) = _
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

end Family

end
end EPI.Moment.Rotation
