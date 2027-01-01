import EPIEllipticBinaryOptimalRectangle

/-! The boundary unit is exactly the original marked multiplier. Equal multiplicities eliminate all node factors. -/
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

theorem period_square (n : ℤ) :
    constantCoeff (period (n-2*(numbers D).x) (s.rho n) s.pointRoot).val ^ 2 =
      s.base (scalar D n s.label) ^ 2 := by
  rw [period,← s.factor_eq,s.factor_square]

theorem equal_scalar (n M : ℤ) (u : ∀ i, D.2 i = M) (σ : Fin 9 → Fin 9) :
    scalar D n σ = w ^ (D.1+4*(numbers D).x-3*M-2*n) := by
  rw [scalar_formula D n M]
  simp [u]

theorem w_order (d : ℤ) (z : d ≠ 0) : w^d ≠ 1 := by
  have h (k : ℕ) (a : 0 < k) : w^k ≠ 1 := Marked.period_order (RingHom.id _) k a
  rcases lt_or_gt_of_ne z with n|p
  · rw [show d = -(↑(-d).toNat:ℤ) by omega,zpow_neg,zpow_natCast]
    exact fun e => h _ (by omega) (inv_eq_one.mp e)
  rw [← Int.toNat_of_nonneg p.le,zpow_natCast]
  exact h _ (by omega)

theorem equal_nonresonance (n M : ℤ) (u : ∀ i, D.2 i = M)
    (a : D.1+4*(numbers D).x-3*M ≠ 2*n) :
    constantCoeff (period (n-2*(numbers D).x) (s.rho n) s.pointRoot).val ^ 2 ≠ 1 := by
  rw [period_square,equal_scalar n M u,← map_pow,← zpow_natCast,← zpow_mul]
  intro c
  exact w_order _ (by omega) (s.base.injective (c.trans (map_one s.base).symm))

end
end EPI.Elliptic.Binary
