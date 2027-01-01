import EPIEllipticBinaryDeleteEdge

/-! A block with m vanishing moments is fixed by its top entry. Reflection exchanges the two ends. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

variable {U : Fin (n+1) → ℤ → K} {c : K}

theorem Silent.sub_scale {g : ℤ → K} (a : Silent N m u) (b : Silent N m g) (d : K) :
    Silent N m (fun v => u v - d * g v) := by
  intro k l
  have t := (a k l).sub ((b k l).mul_left d)
  rw [mul_zero,sub_zero] at t
  apply t.congr_fun
  intro v
  ring

theorem tied_reflection [CharZero K] (e : 2*N = n+2*m)
    (s : ∀ i, Silent N m (U i))
    (cut : ∀ i v, U i v ≠ 0 → v ∈ closedStrip (2*m) N i.val)
    (endpoints : ∀ i, U i.rev m = c * U i (-(m:ℤ))) (i : Fin (n+1)) :
    ∀ d, U i.rev d = c * U i (-d) := by
  have h := ((s i.rev).sub_scale (s i).reflect c).top_unique i.rev.val
  intro d
  apply sub_eq_zero.mp
  apply h _ (sub_eq_zero.mpr (endpoints i)) d
  intro v hv
  by_cases a : U i.rev v = 0
  · have b : U i (-v) ≠ 0 := fun z => hv (by rw [a,z,mul_zero,sub_zero])
    have p := (closed_mem i.val).mp (cut _ _ b)
    rw [Int.even_iff] at p
    apply (closed_mem _).mpr
    rw [Int.even_iff,Fin.val_rev]
    omega
  exact cut _ _ a

end
end EPI.Elliptic.Binary
