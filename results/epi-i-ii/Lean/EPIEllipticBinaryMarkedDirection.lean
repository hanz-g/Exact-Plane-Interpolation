import EPIEllipticBinaryAdaptedSection

/-! The direction persists under field extension and arbitrary regular changes of the two line frames. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {r c : PowerSeries S} {P : (PowerSeries K)ˣ}

def extendAt (S : Type*) [Field S] [Algebra L₀ S] (c : PowerSeries S) (u : L₁) :=
  c * PowerSeries.map (algebraMap L₀ S) u

theorem extend_constant (u : L₁) :
    constantCoeff (extendAt S c u) = constantCoeff c * algebraMap L₀ S (constantCoeff u) := by
  rw [extendAt,map_mul,← coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
    coeff_map,coeff_zero_eq_constantCoeff_apply]

theorem SectionRule.adapted [CharZero K] (a : SectionRule t Z) (b : Z ≠ 0) (q : 0 < t)
    (P : P₀ˣ) (hr : constantCoeff r ≠ 0) (hc : constantCoeff c ≠ 0) :
    let U := wave (n:=1) 1 (point P) Z
    Adapted r (extendAt S c (U 0)) (extendAt S c (U 1)) (traceAt P) t := by
  have h := (a.germs b P q).2
  intro U
  refine ⟨hr,?_,?_⟩
  · rw [extend_constant]
    exact mul_ne_zero hc ((map_ne_zero_iff _ (algebraMap L₀ S).injective).mpr h.direction)
  have e := h.zero
  rw [Algebra.algebraMap_self_apply] at e
  rw [extend_constant,extend_constant,mul_assoc,← map_mul,← mul_add,← map_add]
  dsimp only [U]
  rw [e,map_zero,mul_zero]

end
end EPI.Elliptic.Binary
