import EPIEllipticBinaryIntegralMoment

/-! The marked section and all its logarithmic base jets converge coefficientwise. -/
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

theorem seed_expansion (P : P₀ˣ) (q : 0 < t) :
    Expansion (n:=1) 1 (point P) (seed K t) (markedWave P t) := by
  intro i k
  rw [markedWave,wave,coeff_mk]
  apply Summable.hasSum
  fin_cases i
  · exact moment_sum P (atom_decay q 1) 1 k
  apply (moment_sum P (atom_decay q 0) 1 k).neg.congr
  intro d
  change -(moment 1 (point P) d k * _) = moment 1 (point P) d k * seed K t 1 d
  simp [seed]

theorem Expansion.scale {P : L₀ˣ} {U : Fin (n+1) → L₁}
    (h : Expansion N P A U) (r : L₀) :
    Expansion N P (fun i d => r * A i d) (fun i => C r * U i) := by
  intro i k
  rw [coeff_C_mul]
  exact ((h i k).mul_left r).congr_fun fun d => mul_left_comm _ _ _

end
end EPI.Elliptic.Binary
