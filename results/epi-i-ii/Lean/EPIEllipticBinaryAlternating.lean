import EPIEllipticBinaryOddSquare

/-! Precisely half of the components need the last coefficient when h is odd. -/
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
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct

theorem odd_orders (a : 0 < h) (b : Odd h) (i : ℕ) :
    squareOrders h N i = h/2 + if Even (N-h/2-i) then 1 else 0 := by
  rw [squareOrders,ite_eq_left b,stripOrders]
  let d : ℕ := if Even (N-h/2-i) then 1 else 0
  have t : (closedStrip h N i).card = (h/2).toNat+d := by
    rw [← Finset.card_range ((h/2).toNat+d)]
    refine Finset.card_bij (fun v _ => (v+h/2).toNat / 2) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_range]
      rw [closed_mem,Int.even_iff] at hv
      dsimp [d]
      split <;> rename_i u <;> rw [Int.even_iff] at u <;> omega
    · intro u hu v hv z
      rw [closed_mem,Int.even_iff] at hu hv
      omega
    intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨2*(k:ℤ)-h/2+(1-d),?_,?_⟩
    · rw [closed_mem,Int.even_iff]
      unfold d at *
      by_cases t : Even (N-h/2-i)
      · rw [ite_eq_left t] at hk ⊢
        rw [Int.even_iff] at t
        omega
      rw [ite_eq_right t] at hk ⊢
      rw [Int.even_iff] at t
      omega
    unfold d
    split <;> omega
  rw [t]
  unfold d
  split <;> omega

end
end EPI.Elliptic.Binary
