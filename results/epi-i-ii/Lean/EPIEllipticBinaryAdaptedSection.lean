import EPIEllipticBinaryConvergentSection

/-! Every nonzero distinguished section yields the adapted direction with its actual germs. -/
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

theorem SectionRule.germs [CharZero K] (a : SectionRule t Z) (b : Z ≠ 0)
    (P : P₀ˣ) (q : 0 < t) :
    let U := wave (n:=1) 1 (point P) Z
    Expansion (n:=1) 1 (point P) Z U ∧ Adapted 1 (U 0) (U 1) (traceAt P) t := by
  obtain ⟨r,e,_⟩ := a.unique
  have hr : r ≠ 0 := fun g => b (by rw [e,g,zero_smul])
  have h : Expansion (n:=1) 1 (point P) Z (fun i => C r * markedWave P t i) := by
    rw [e]
    exact (seed_expansion P q).scale r
  have d := seed_adapted P q
  intro U
  dsimp only [U]
  rw [← h.eq_wave]
  refine ⟨h,d.line,?_,?_⟩
  · rw [map_mul,constantCoeff_C]
    exact mul_ne_zero hr d.direction
  rw [map_mul,map_mul,constantCoeff_C,mul_assoc,← mul_add,d.zero,mul_zero]

end
end EPI.Elliptic.Binary
