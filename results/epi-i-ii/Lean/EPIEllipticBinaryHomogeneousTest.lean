import EPIEllipticBinaryCompanionRatio

/-! Explicit homogeneous substitution for the section and an arbitrary local companion. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₀" => PowerSeries S
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


theorem aligned_reframe (a u v : B₀) (x : Rows S n) :
    aligned a u v (reframe δ n x) = Polynomial.C a *
      (shifted δ x).comp (Polynomial.C u + Polynomial.C v * Polynomial.X) := by
  rw [aligned]
  apply congrArg (Polynomial.C a * ·)
  rw [Polynomial.comp,Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (shifted_degree δ x))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fromTop_reframe _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_comm]

theorem homogeneous_form (a u v : B₀) (x : Rows S n) :
    let L := Polynomial.C u + Polynomial.C v * Polynomial.X
    aligned a u v (reframe δ n x) = Polynomial.C a *
      ∑ j ∈ Finset.range (n+1), L^j * (1+Polynomial.C δ * L)^(n-j) * Polynomial.C (fromTop x j) := by
  simp only [aligned_reframe,shifted,Polynomial.sum_comp,Polynomial.mul_comp,
    Polynomial.C_comp,Polynomial.X_comp,Polynomial.pow_comp,Polynomial.add_comp,Polynomial.one_comp]

end
end EPI.Elliptic.Binary
