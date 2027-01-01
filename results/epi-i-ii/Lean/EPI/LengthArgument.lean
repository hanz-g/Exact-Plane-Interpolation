import EPI.LeadingForms

/-! Length saturation for a predicted sequence of leading subspaces. The remaining codimension is tracked additively, without infinite sums. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {p : ι → K × K}
variable {target : ℕ → Submodule K (R K)} {cost : ℕ → ℕ}

structure Forecast (w : ι → ℕ) (p : ι → K × K)
    (target : ℕ → Submodule K (R K)) (cost : ℕ → ℕ) : Prop where
  start : cost 0 = jetLength w
  stop : ∃ D, ∀ k, D ≤ k → cost k = 0
  finite : ∀ k, Module.Finite K (target k)
  bound : ∀ k, symbol w p k ≤ target k
  step : ∀ k, cost k + finrank K (target k) = cost (k+1) + (k+1)

theorem Forecast.monotone (v : Forecast w p target cost) (k : ℕ) :
    planeDim w p (k+1) + (tri k + cost k) ≤ planeDim w p k + (tri (k+1) + cost (k+1)) := by
  let := v.finite k
  have h := Submodule.finrank_mono (v.bound k)
  have a := v.step k
  have e := graded w p k
  rw [tri_step]
  omega

theorem Forecast.le (v : Forecast w p target cost) (k : ℕ) :
    planeDim w p k + jetLength w ≤ tri k + cost k := by
  induction k with
  | zero =>
    rw [← filtered_rank,filtered_zero,finrank_bot,v.start]
    simp
  | succ k h =>
    have e := v.monotone k
    omega

theorem Forecast.ge (v : Forecast w p target cost) (k : ℕ) :
    tri k + cost k ≤ planeDim w p k + jetLength w := by
  obtain ⟨D,h⟩ := v.stop
  suffices ∀ r k : ℕ, D ≤ k+r → tri k + cost k ≤ planeDim w p k + jetLength w by
    exact this D k (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    rw [h k (by omega)]
    have e := space_lower w p k
    omega
  | succ r ih =>
    intro k hk
    have a := ih (k+1) (by omega)
    have b := v.monotone k
    omega

theorem Forecast.dimension (v : Forecast w p target cost) (k : ℕ) :
    planeDim w p k + jetLength w = tri k + cost k :=
  le_antisymm (v.le k) (v.ge k)

theorem Forecast.exact (v : Forecast w p target cost) (k : ℕ) :
    symbol w p k = target k := by
  let := v.finite k
  apply Submodule.eq_of_le_of_finrank_le (v.bound k)
  have a := v.step k
  have b := v.dimension k
  have c := v.dimension (k+1)
  have e := graded w p k
  rw [tri_step] at c
  omega

theorem Forecast.regular (v : Forecast w p target cost) (k : ℕ) (h : cost k = 0) :
    planeExact w p k := by
  have e := v.dimension k
  unfold planeExact
  omega

end
end EPI.Leading
