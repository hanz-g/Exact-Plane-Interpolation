import EPIEllipticBinaryOddPair

/-! Odd height gives a square map without a period test. The surplus in the uniform rectangle is unnecessary. -/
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

theorem odd_bijective (b : Odd h) :
    Function.Bijective (readJet (stripOrders h N) (extendRows S (waveLinear q p e L P))) := by
  have u := strip_extended (S:=S) q p e L P
  refine ⟨u,range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [← (LinearEquiv.ofInjective _ u).finrank_eq,finrank_baseChange,finrank_pi]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((base_dimension q e (point L)).2.trans (strip_card e b).symm)

def squareOrders (h N : ℤ) : ℕ → ℤ :=
  if Odd h then stripOrders h N else fun _ => h/2

theorem square_orders_le (a : 0 < h) (j : ℕ) :
    squareOrders h N j ≤ (h+1)/2 := by
  unfold squareOrders
  split
  · rename_i z
    have v := closed_card h N j
    rcases z with ⟨a,ha⟩
    unfold stripOrders
    omega
  dsimp only
  omega

end
end EPI.Elliptic.Binary
