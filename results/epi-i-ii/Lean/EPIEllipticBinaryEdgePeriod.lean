import EPIEllipticBinaryEdgeSquare

/-! In even height, the two extreme values are related by exactly the marked period. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}
variable {k : ℕ} {u : ℤ → K}

def period (h : ℤ) (L P : P₀ˣ) := L * P ^ h

theorem Base.value_boundary (a : Base (2*m) N (point L) A) (P : P₀ˣ) (i : Fin (n+1)) :
    valueAt N P A i.rev m =
    (point (period (2*m) L P)).val * valueAt N P A i (-(m:ℤ)) := by
  have b := a.next i (-(m:ℤ))
  rw [show -(m:ℤ)+2*m = m by ring,show 2*(-(m:ℤ))+2*m = 0 by ring,
    mul_zero,zpow_zero,mul_one] at b
  have y : (point (period (2*m) L P)).val =
      (point L).val * (point P).val^(2*(m:ℤ)) := by
    rw [← Units.val_zpow_eq_zpow_val,point,point,point,period,map_mul,map_zpow]
    rfl
  rw [valueAt,valueAt,b,y,show (m:ℤ)+N = 2*m+(-m+N) by ring,
    zpow_add₀ (point P).ne_zero]
  ring

end
end EPI.Elliptic.Binary
