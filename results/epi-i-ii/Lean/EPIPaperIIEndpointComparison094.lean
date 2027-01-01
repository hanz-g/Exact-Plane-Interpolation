import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Paper II, Lemmas 10.2 and 10.4. The upper endpoint always supplies
the larger of the two real bounds. The two nef assumptions are unchanged. -/
namespace EPI.Endpoint
noncomputable section
set_option autoImplicit false
variable {p : ℕ}

/-- The gap in the plane estimate is at least (p - √p)/2.
Equality holds for constant nonnegative orders. -/
theorem plane_gap (a : Fin p → ℝ) :
    let t := ∑ i, a i
    let r := Real.sqrt (∑ i, (a i)^2)
    let s := Real.sqrt (∑ i, (a i+1)^2)
    0 ≤ ((p : ℝ)-Real.sqrt p)/2 ∧
      ((p : ℝ)-Real.sqrt p)/2 ≤ (t+p-s)/2-(t-r)/2 := by
  intro t r s
  have h : Real.sqrt (p:ℝ) ≤ p := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (show p ≤ p^2 from by nlinarith [Nat.zero_le ((p-1)*p)])
  have f : t ≤ r * Real.sqrt p := by
    simpa [t,r] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a (fun _ => 1)
  have m : s ≤ r + Real.sqrt p := by
    refine Real.sqrt_le_iff.mpr ⟨by unfold r; positivity, ?_⟩
    have e : ∑ i, (a i+1)^2 = (∑ i, (a i)^2) + 2*t + p := by
      simp only [t,add_sq,mul_one,one_pow,Finset.sum_add_distrib,← Finset.mul_sum]
      simp
    have h₁ : r^2 = ∑ i, (a i)^2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
    rw [e]
    nlinarith only [f,h₁,h₂]
  constructor <;> linarith only [h,m]

theorem plane_max (a : Fin p → ℝ) :
    let t := ∑ i, a i
    let r := Real.sqrt (∑ i, (a i)^2)
    let s := Real.sqrt (∑ i, (a i+1)^2)
    max (t-r) (t+p-s)/2 = (t+p-s)/2 := by
  intro t r s
  obtain ⟨u,v⟩ := plane_gap a
  rw [max_eq_right (show t-r ≤ t+p-s by linarith only [u,v])]

/-- Exact separation of the two ruled bounds, including p = 0. -/
theorem ruled_gap (w : Fin p → ℝ) (X : ℝ) (hx : 0 < X) :
    let A := ∑ i, (w i)^2
    let T := ∑ i, w i
    (T+p)/2 - (A+2*T+p)/(2*(X+2)) - (T/2 - A/(2*X)) =
      (p:ℝ)/4 + (∑ i, (w i - X/2)^2)/(X*(X+2)) := by
  intro A T
  have e : ∑ i, (w i - X/2)^2 = A - T*X + p*(X/2)^2 := by
    simp only [A,T,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [e]
  field_simp
  ring

theorem ruled_max (w : Fin p → ℝ) (X : ℝ) (hx : 0 < X) :
    let A := ∑ i, (w i)^2
    let T := ∑ i, w i
    max (T/2-A/(2*X)) ((T+p)/2-(A+2*T+p)/(2*(X+2))) =
      (T+p)/2-(A+2*T+p)/(2*(X+2)) := by
  intro A T
  apply max_eq_right
  apply sub_nonneg.mp
  rw [ruled_gap w X hx]
  positivity

/-- Constant nonnegative plane orders realize the lower bound for the gap. -/
theorem plane_gap_constant (p : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    let t := ∑ _i : Fin p, c
    let r := Real.sqrt (∑ _i : Fin p, c^2)
    let s := Real.sqrt (∑ _i : Fin p, (c+1)^2)
    (t+p-s)/2-(t-r)/2 = ((p : ℝ)-Real.sqrt p)/2 := by
  have norm (x : ℝ) (hx : 0 ≤ x) :
      Real.sqrt (∑ _i : Fin p, x^2) = Real.sqrt p * x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx]
  dsimp only
  rw [norm c hc, norm (c+1) (by positivity)]
  ring

/-- A minimum gap in the ruled estimate forces every order, also for p = 0. -/
theorem ruled_gap_eq_iff (w : Fin p → ℝ) (X : ℝ) (hx : 0 < X) :
    let A := ∑ i, (w i)^2
    let T := ∑ i, w i
    (T+p)/2 - (A+2*T+p)/(2*(X+2)) - (T/2 - A/(2*X)) = (p:ℝ)/4 ↔
      ∀ i, w i = X/2 := by
  intro A T
  rw [ruled_gap w X hx, add_eq_left, div_eq_zero_iff,
    or_iff_left (show X*(X+2) ≠ 0 by positivity),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i - X/2))]
  simp [sub_eq_zero]

end
end EPI.Endpoint
