import EPIEllipticBinaryWaveLinear

/-! A logarithmic germ recovers all (n+1)h/2 independent coordinates, without a balance assumption. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)

theorem wave_dimension :
    Module.Finite L₀ (LinearMap.range (waveLinear q p e L P)) ∧
    2 * Module.finrank L₀ (LinearMap.range (waveLinear q p e L P)) = (n+1)*h.toNat := by
  let F := LinearEquiv.ofInjective _ (wave_injective q p e L P)
  let _ := (base_dimension q e (point L)).1
  refine ⟨Module.Finite.of_surjective F.toLinearMap F.surjective,?_⟩
  rw [← F.finrank_eq]
  exact (base_dimension q e (point L)).2

end
end EPI.Elliptic.Binary
