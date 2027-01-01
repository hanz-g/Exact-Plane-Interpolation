import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Paper II, Lemma 4.4. The official simultaneous Dirichlet theorem gives arbitrarily large
integral denominators with arbitrarily small absolute simultaneous errors, simply by scaling a
sufficiently good approximation. The signed positive error at an irrational coordinate can be
chosen arbitrarily small without a circle-density axiom. -/
namespace BiranII
set_option autoImplicit false
noncomputable section

theorem original_exists_large_simultaneous_approximation
    {n : ℕ} (w : Fin n → ℝ) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : Fin n → ℤ), D < q ∧
      ∀ i, |(q : ℝ) * w i - (p i : ℝ)| < ε := by
  let M := D+1
  have hM : (0 : ℝ) < (M : ℝ) := by
    dsimp [M]
    positivity
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (div_pos hε hM)
  obtain ⟨p,q,hq,_hqUpper,hA⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt w (n := N+1) (Nat.succ_pos N)
  have hqM : M ≤ M*q := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left M (Nat.succ_le_iff.mpr hq))
  refine ⟨M*q,fun i => (M : ℤ)*p i,by omega,?_⟩
  intro i
  have hA' : |(q : ℝ)*w i - (p i : ℝ)| < ε/(M : ℝ) := by
    have hi := hA i
    rw [Nat.cast_add,Nat.cast_one] at hi
    exact hi.trans hN
  have hh : ((M*q : ℕ) : ℝ)*w i - (((M : ℤ)*p i : ℤ) : ℝ) =
      (M : ℝ)*((q : ℝ)*w i - (p i : ℝ)) := by
    push_cast
    ring
  rw [hh,abs_mul,abs_of_pos hM]
  calc
    _ < (M : ℝ)*(ε/(M : ℝ)) := mul_lt_mul_of_pos_left hA' hM
    _ = ε := by rw [mul_comm,div_mul_cancel₀ _ hM.ne']

theorem original_irrational_small_signed_error
    {x ε : ℝ} (hx : Irrational x) (hε : 0 < ε) :
    ∃ b e : ℤ, 0 < (b : ℝ)*x - (e : ℝ) ∧ (b : ℝ)*x - (e : ℝ) < ε := by
  obtain ⟨q,p,hq,hA⟩ :=
    original_exists_large_simultaneous_approximation (n := 1) (fun _ => x) 0 hε
  let z : ℝ := (q : ℝ)*x - (p 0 : ℝ)
  have hsmall : |z| < ε := hA 0
  have hqR : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  have hnz : z ≠ 0 := by
    intro h
    apply hx.ne_rational (p 0) (q : ℤ)
    push_cast
    exact (eq_div_iff hqR).2 ((mul_comm x (q : ℝ)).trans (sub_eq_zero.mp h))
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · refine ⟨-(q : ℤ),-p 0,?_,?_⟩
    · push_cast
      dsimp [z] at hneg
      linarith
    · push_cast
      rw [abs_of_neg hneg] at hsmall
      dsimp [z] at hsmall
      linarith
  · refine ⟨(q : ℤ),p 0,?_,?_⟩
    · push_cast
      exact hpos
    · push_cast
      rw [abs_of_pos hpos] at hsmall
      exact hsmall

end
end BiranII
