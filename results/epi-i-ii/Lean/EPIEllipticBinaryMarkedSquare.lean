import EPIEllipticBinarySquareOrders

/-! The actual marked period is needed only in even degree. -/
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
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

def chartOrders (D : Coble.Div) (n : ℕ) :=
  squareOrders ((n:ℤ)-2*(numbers D).x) ((n:ℤ)-(numbers D).x)

def RegularPeriod (s : Torus K D) (n : ℕ) : Prop :=
  Even n → s.base (scalar D n s.label) ^ 2 ≠ 1

theorem chart_orders_le (D : Coble.Div) (n : ℕ) (q : 0 < (n:ℤ)-2*(numbers D).x) (i : ℕ) :
    chartOrders D n i ≤ (n+1:ℤ)/2-(numbers D).x := by
  have a := square_orders_le (N:=(n:ℤ)-(numbers D).x) q i
  unfold chartOrders
  omega

theorem chart_orders_odd (D : Coble.Div) (n : ℕ) (q : 0 < (n:ℤ)-2*(numbers D).x)
    (o : Odd n) (i : ℕ) :
    chartOrders D n i = (n:ℤ)/2-(numbers D).x +
      if Even ((n+1:ℤ)/2-i) then 1 else 0 := by
  have b : Odd ((n:ℤ)-2*(numbers D).x) := by
    rcases o with ⟨a,h⟩
    exact ⟨a-(numbers D).x,by omega⟩
  rw [chartOrders,odd_orders q b,show (n:ℤ)-(numbers D).x-((n:ℤ)-2*(numbers D).x)/2 =
    ((n+1:ℤ)/2) by omega]
  congr 1
  omega

theorem chart_square (c : RegularPeriod s n) :
    Function.Bijective (readJet (chartOrders D n) (extendRows S (waveLinear q p
      (N:=(n:ℤ)-(numbers D).x) (by ring) (s.rho n) s.pointRoot))) := by
  apply square_orders_bijective
  intro a
  rw [period_square s n]
  apply c
  rw [Int.even_iff] at a
  rw [Nat.even_iff]
  omega

end
end EPI.Elliptic.Binary
