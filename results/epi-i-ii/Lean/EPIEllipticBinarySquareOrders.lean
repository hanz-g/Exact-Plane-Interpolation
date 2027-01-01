import EPIEllipticBinaryAlternating

/-! In both parities, an explicit minimal set of base Taylor coefficients determines the entire section. -/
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

theorem square_orders_bijective
    (c : Even h → constantCoeff (period h L P).val ^ 2 ≠ 1) :
    Function.Bijective (readJet (squareOrders h N) (extendRows S (waveLinear q p e L P))) := by
  by_cases z : Odd h
  · rw [squareOrders,ite_eq_left z]
    exact odd_bijective q p e L P z
  have a : Even h := Int.not_odd_iff_even.mp z
  let d := h.toNat/2
  have t : h = 2*(d:ℤ) := by
    rw [Int.even_iff] at a
    unfold d
    omega
  have b : h/2 = (d:ℤ) := by omega
  have g := c a
  rw [squareOrders,ite_eq_right z,b]
  have r : 0 < d := by omega
  generalize d = m at *
  subst h
  exact square_bijective p L P r e g

end
end EPI.Elliptic.Binary
