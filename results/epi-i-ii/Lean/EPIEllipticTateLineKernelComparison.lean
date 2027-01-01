import EPIEllipticTateLineDoubleBlocks

/-! Binary vanishing implies the intrinsic scalar test, without requiring the input rows to be a basis or choosing the functions separately. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

open Homogeneous
variable {n N : ℕ} {l r L R δ : PowerSeries K}
  {v : Fin (n+1) → Kˣ → K} {T : Fin (n+1) → PowerSeries K}
  {J : Disc (sq_lt hq) p}

variable {s : ℕ → ℤ} {x y : PowerSeries (PowerSeries K)}

variable [CharZero K] {m : ℤ}
variable {A W : Fin (n+1) → ℤ → K}

theorem ScalarSection.realize {W : ℤ → K} {T : P₀}
    (hq : ‖(q : K)‖ < 1) (hd : 0 < N) (h : ScalarSection q p c N W T) :
    (∃ F, Expansion hq c N F W) ∧ taylor 2 p W = T := by
  let f : Space q c N := ⟨W,h.1⟩
  refine ⟨⟨_,hd,f,rfl,fun _ => rfl⟩,?_⟩
  exact PowerSeries.ext fun k => (moment_sum (hq:=hq) hd f p 2 k).unique (h.2 k)

theorem compare_kernels (hq : ‖(q : K)‖ < 1) (hp : cl q p ≠ 1) (d : n < 2*N)
    (b : Stair n s) (o : Centre q p x y)
    (h : BinaryKernel q p (p^n/a) n ((n:ℤ)-N) s x y) :
    ScalarKernel q p a n N s := by
  intro W T e f
  have j := fun i => (e i).realize hq (by omega)
  choose v w using fun i => (j i).1
  rw [show T = fun i => taylor 2 p (W i) by exact (funext fun i => (j i).2).symm] at f
  obtain ⟨A,u,t,z,r⟩ := transfer hq hp (by decide : (2:ℤ) ≠ 0) d w b f (o.origin hq)
  apply r
  refine h A (fun i => taylor 2 p (A i)) t ?_ z
  intro i k
  exact moment_sum (hq:=sq_lt hq) (by omega)
    (⟨A i,u i⟩ : Space (q^2) (residualWeight q p a N n i.val) (2*N-n)) p 2 k

end
end EPI.Elliptic.TateLine
