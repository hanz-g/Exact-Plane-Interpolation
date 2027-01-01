import EPIEllipticBinaryReadLaurent

/-! A unique lowest Laurent term survives arbitrary summable tails. -/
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
variable {Y : (LaurentSeries K)ˣ} {r : ℤ} {u : ℤ → LaurentSeries K}


theorem dominant_sum (h : Summable u) {d : ℤ} (w : u d ≠ 0)
    (l : ∀ e, u e ≠ 0 → e ≠ d → (u d).order < (u e).order) :
    (∑' i, u i) ≠ 0 := by
  intro b
  let r := (u d).order
  have t := h.hasSum.map (readCoeff K r) (read_continuous r)
  rw [b,map_zero] at t
  have f (e : ℤ) (he : e ≠ d) : (readCoeff K r ∘ u) e = 0 := by
    by_cases z : u e = 0
    · rw [Function.comp_apply,z,map_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (l e z he)
  have g := t.unique (hasSum_single d f)
  have n := HahnSeries.leadingCoeff_ne_zero.mpr w
  rw [HahnSeries.leadingCoeff_eq] at n
  exact n g.symm

end
end EPI.Elliptic.Binary
