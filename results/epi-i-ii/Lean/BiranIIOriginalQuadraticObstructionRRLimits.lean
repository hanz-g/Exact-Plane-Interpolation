import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Paper II, Proposition 4.3: the genuine convergent RR polynomial calculation for arbitrary
finitely many total-transform coordinates. No geometric effectivity statement is assumed here;
the native caller must supply the actual RR evaluation and divisor multiplication, and the
previous actual geometric H² vanishing. -/
namespace BiranII.JointOrdinary
open Filter Topology
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/-- The real evaluation of the actual surface RR polynomial with
constant Euler characteristic c and linear form lambdaH on the primitive
total-transform classes. Their signs are D=dH-Σ m_i E_i. -/
def originalRRPolynomial {n : ℕ} (c lambdaH : ℝ) (ν : Fin n → ℝ)
    (d : ℤ) (m : Fin n → ℤ) : ℝ :=
  c + (((d : ℝ)^2 - ∑ i, (m i : ℝ)^2) +
    ((d : ℝ)*lambdaH - ∑ i, (m i : ℝ)*ν i))/2

theorem original_rr_normalized_limit {n : ℕ} (c lambdaH : ℝ) (ν : Fin n → ℝ)
    (R : ℕ → ℝ) (d : ℕ → ℤ) (m : ℕ → Fin n → ℤ)
    (x : ℝ) (y : Fin n → ℝ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 x))
    (hm : ∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (y i))) :
    Tendsto (fun j => originalRRPolynomial c lambdaH ν (d j) (m j)/(R j)^2) atTop
      (𝓝 ((x^2 - ∑ i, y i^2)/2)) := by
  classical
  have hInv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hConst : Tendsto (fun j => c*((R j)⁻¹)^2) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    simpa using hc.mul (hInv.pow 2)
  have hSq := (hd.pow 2).sub
    (tendsto_finsetSum Finset.univ (fun i _ => (hm i).pow 2))
  have hLin := (hd.mul_const lambdaH).sub
    (tendsto_finsetSum Finset.univ (fun i _ => (hm i).mul_const (ν i)))
  have hNorm : Tendsto
      (fun j => c*((R j)⁻¹)^2 +
        (((d j : ℝ)/R j)^2 - (∑ i, ((m j i : ℝ)/R j)^2) +
          (((d j : ℝ)/R j)*lambdaH - (∑ i, ((m j i : ℝ)/R j)*ν i))*(R j)⁻¹)/2)
      atTop (𝓝 ((x^2 - ∑ i, y i^2)/2)) := by
    simpa using hConst.add ((hSq.add (hLin.mul hInv)).div_const 2)
  refine hNorm.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with j hj
  have hSumSq :
      (∑ i, ((m j i : ℝ)/R j)^2) = (∑ i, (m j i : ℝ)^2)/(R j)^2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => div_pow _ _ _)
  have hSumLin :
      (∑ i, ((m j i : ℝ)/R j)*ν i) = (∑ i, (m j i : ℝ)*ν i)/R j := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSumSq,hSumLin]
  unfold originalRRPolynomial
  field_simp [hj.ne']

/-- Exact quadratic RR obstruction on the original normalized finite
coordinate sequences and fixed negative curve class. The residual is
the same dH-Σm_i E_i minus the natural floor multiple of that class.
The positive part of the original Euler polynomial is kept, even if
it is nonzero in individual degrees. -/
theorem original_quadratic_rr_obstruction_limits
    {n : ℕ} (c lambdaH : ℝ) (ν : Fin n → ℝ)
    (R : ℕ → ℝ) (d : ℕ → ℤ) (m : ℕ → Fin n → ℤ)
    (w : Fin n → ℝ) (a : ℤ) (b : Fin n → ℤ)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ)/R j) atTop (𝓝 1))
    (hm : ∀ i, Tendsto (fun j => (m j i : ℝ)/R j) atTop (𝓝 (w i)))
    (hIso : (∑ i, w i^2) = 1)
    (hNeg : (a : ℝ) - ∑ i, w i*(b i : ℝ) < 0) :
    ∃ θ ε : ℝ, 0 < θ ∧ 0 < ε ∧
      let e (j : ℕ) : ℕ := ⌊θ*R j⌋₊
      let D (j : ℕ) : ℤ := d j - (e j : ℤ)*a
      let M (j : ℕ) (i : Fin n) : ℤ := m j i - (e j : ℤ)*b i
      ∀ᶠ j in atTop, -2 ≤ D j ∧
        ε*(R j)^2 ≤ originalRRPolynomial c lambdaH ν (D j) (M j) -
          max (originalRRPolynomial c lambdaH ν (d j) (m j)) 0 := by
  classical
  let p : ℝ := (a : ℝ) - ∑ i, w i*(b i : ℝ)
  let q : ℝ := (a : ℝ)^2 - ∑ i, (b i : ℝ)^2
  let θ : ℝ := min (1/(2*(|(a : ℝ)|+1))) (-p/(|q|+1))
  have hp : p < 0 := hNeg
  have hθ : 0 < θ := lt_min (by positivity) (div_pos (neg_pos.mpr hp) (by positivity))
  have hBoundA : θ*(2*(|(a : ℝ)|+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hBoundQ : θ*(|q|+1) ≤ -p :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hAbsA := mul_le_mul_of_nonneg_left (le_abs_self (a : ℝ)) hθ.le
  have hDegPos : 0 < 1-θ*(a : ℝ) := by
    nlinarith only [hBoundA,hAbsA,hθ.le]
  have hAbsQ := mul_le_mul_of_nonneg_left (neg_abs_le q) hθ.le
  have hQLower : p ≤ θ*q := by
    nlinarith only [hBoundQ,hAbsQ,hθ.le]
  have hQLower' := mul_le_mul_of_nonneg_left hQLower hθ.le
  have hpθ : θ*p < 0 := mul_neg_of_pos_of_neg hθ hp
  let δ : ℝ := (-2*θ*p + θ^2*q)/2
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith only [hQLower',hpθ]
  let e (j : ℕ) : ℕ := ⌊θ*R j⌋₊
  let D (j : ℕ) : ℤ := d j - (e j : ℤ)*a
  let M (j : ℕ) (i : Fin n) : ℤ := m j i - (e j : ℤ)*b i
  have he : Tendsto (fun j => (e j : ℝ)/R j) atTop (𝓝 θ) :=
    (tendsto_nat_floor_mul_div_atTop hθ.le).comp hR
  have hD : Tendsto (fun j => (D j : ℝ)/R j) atTop (𝓝 (1-θ*(a : ℝ))) := by
    simpa only [D,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_div,div_mul_eq_mul_div]
      using hd.sub (he.mul_const (a : ℝ))
  have hM (i : Fin n) :
      Tendsto (fun j => (M j i : ℝ)/R j) atTop (𝓝 (w i-θ*(b i : ℝ))) := by
    simpa only [M,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_div,div_mul_eq_mul_div]
      using (hm i).sub (he.mul_const (b i : ℝ))
  have hs :
      (∑ i, (w i-θ*(b i : ℝ))^2) =
        (∑ i, w i^2) - (2*θ)*(∑ i, w i*(b i : ℝ)) + θ^2*(∑ i, (b i : ℝ)^2) := by
    calc
      _ = ∑ i, (w i^2 - (2*θ)*(w i*(b i : ℝ)) + θ^2*(b i : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  have hSquare :
      (1-θ*(a : ℝ))^2 - ∑ i, (w i-θ*(b i : ℝ))^2 =
        -2*θ*p+θ^2*q := by
    rw [hs,hIso]
    dsimp [p,q]
    ring
  have hOrig : Tendsto (fun j => originalRRPolynomial c lambdaH ν (d j) (m j)/(R j)^2)
      atTop (𝓝 0) := by
    simpa [hIso] using original_rr_normalized_limit c lambdaH ν R d m 1 w hR hd hm
  have hRes : Tendsto (fun j => originalRRPolynomial c lambdaH ν (D j) (M j)/(R j)^2)
      atTop (𝓝 δ) := by
    have h := original_rr_normalized_limit c lambdaH ν R D M (1-θ*(a : ℝ))
      (fun i => w i-θ*(b i : ℝ)) hR hD hM
    rw [hSquare] at h
    exact h
  refine ⟨θ,δ/4,hθ,by positivity,?_⟩
  change ∀ᶠ j in atTop, -2 ≤ D j ∧
    (δ/4)*(R j)^2 ≤ originalRRPolynomial c lambdaH ν (D j) (M j) -
      max (originalRRPolynomial c lambdaH ν (d j) (m j)) 0
  filter_upwards [hR.eventually (eventually_gt_atTop 0),
      hD.eventually (eventually_gt_nhds hDegPos),
      hOrig.eventually (eventually_lt_nhds (show 0 < δ/4 by positivity)),
      hRes.eventually (eventually_gt_nhds (show δ/2 < δ by linarith))] with j hj hdj hoj hrj
  have hdReal : 0 < (D j : ℝ) := by
    simpa using (lt_div_iff₀ hj).mp hdj
  have hdInt : 0 < D j := by exact_mod_cast hdReal
  have hR2 : 0 < (R j)^2 := by positivity
  have hO := (div_lt_iff₀ hR2).mp hoj
  have hRres := (lt_div_iff₀ hR2).mp hrj
  have hMax : max (originalRRPolynomial c lambdaH ν (d j) (m j)) 0 ≤ (δ/4)*(R j)^2 :=
    max_le hO.le (by positivity)
  exact ⟨by omega,by nlinarith only [hRres,hMax]⟩

end
end BiranII.JointOrdinary
