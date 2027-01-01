import EPIPaperICobleWBranchSeries
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Lean.Elab.Tactic.Omega

/-! Original Paper I (13.4): a row f_j(y) (z-y²)^j contributes precisely
ϑ^j w^(2j) f_j(a+w). This verifies the branch weight and the upper degree
of the leading polynomial using the same literal polynomial source,
independently of the geometric extending-section constraints. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open scoped BigOperators Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

def translateYToSeries (a : K) : K[X] →+* PowerSeries K :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X)

theorem branchSeriesMap_Y_row (a : K) (p : K[X]) :
    branchSeriesMap K a (Polynomial.C p) = PowerSeries.map Polynomial.C (translateYToSeries K a p) := by
  have he : Polynomial.eval₂RingHom (pointConst K) (branchY K a) =
      (PowerSeries.map Polynomial.C).comp (translateYToSeries K a) := by
    apply Polynomial.ringHom_ext
    · intro c
      change (Polynomial.C c).eval₂ (pointConst K) (branchY K a) =
        PowerSeries.map Polynomial.C ((Polynomial.C c).eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X))
      rw [Polynomial.eval₂_C,Polynomial.eval₂_C,PowerSeries.map_C]
      rfl
    · change Polynomial.X.eval₂ (pointConst K) (branchY K a) =
        PowerSeries.map Polynomial.C (Polynomial.X.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X))
      rw [Polynomial.eval₂_X,Polynomial.eval₂_X,map_add,PowerSeries.map_C,PowerSeries.map_X]
      rfl
  change (Polynomial.C p).eval₂ (Polynomial.eval₂RingHom (pointConst K) (branchY K a)) (branchZ K a) = _
  rw [Polynomial.eval₂_C]
  exact RingHom.congr_fun he p

def originalGraphExpandedPolynomial (p : ℕ) (rows : Fin (p+1) → K[X]) : WChartRing K :=
  ∑ j : Fin (p+1), Polynomial.C (rows j) * (Z K - (Y K)^2)^j.val

theorem branchSeriesCoeff_of_one_graphRow (a : K) (p : K[X]) (j i : ℕ) :
    PowerSeries.coeff i (branchSeriesMap K a (Polynomial.C p * (Z K - (Y K)^2)^j)) =
      if 2*j ≤ i then Polynomial.monomial j (PowerSeries.coeff (i-2*j) (translateYToSeries K a p))
        else 0 := by
  let f := PowerSeries.map Polynomial.C (translateYToSeries K a p)
  let θ : K[X] := Polynomial.X
  let w : BranchSeries K := PowerSeries.X
  have hm : branchSeriesMap K a (Polynomial.C p * (Z K - (Y K)^2)^j) =
      w^(2*j) * (PowerSeries.C (θ^j) * f) := by
    rw [map_mul,map_pow,branchSeriesMap_Z_sub_square,branchSeriesMap_Y_row]
    change f * (PowerSeries.C θ * w^2)^j = w^(2*j) * (PowerSeries.C (θ^j) * f)
    rw [mul_pow,← pow_mul, map_pow]
    ac_rfl
  rw [hm,PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_map]
    change θ^j * Polynomial.C (PowerSeries.coeff (i-2*j) (translateYToSeries K a p)) = _
    rw [mul_comm,Polynomial.C_mul_X_pow_eq_monomial]
  · rfl

theorem branchSeriesCoeff_of_graphRows (a : K) (p : ℕ) (rows : Fin (p+1) → K[X]) (i : ℕ) :
    PowerSeries.coeff i (branchSeriesMap K a (originalGraphExpandedPolynomial K p rows)) =
      ∑ j : Fin (p+1), if 2*j.val ≤ i then
        Polynomial.monomial j.val (PowerSeries.coeff (i-2*j.val) (translateYToSeries K a (rows j)))
      else 0 := by
  rw [originalGraphExpandedPolynomial,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => branchSeriesCoeff_of_one_graphRow K a (rows j) j.val i

theorem branchSeriesCoeff_of_graphRows_degree (a : K) (p : ℕ) (rows : Fin (p+1) → K[X]) (i : ℕ) :
    (PowerSeries.coeff i (branchSeriesMap K a (originalGraphExpandedPolynomial K p rows))).natDegree ≤ i/2 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [branchSeriesCoeff_of_graphRows,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : 2*k.val ≤ i
  · have hne : k.val ≠ j := by omega
    simp only [ite_eq_left h, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hne]
  · simp only [ite_eq_right h,Polynomial.coeff_zero]

theorem branchSeriesCoeff_of_graphRows_nth_row (a : K) (p : ℕ) (rows : Fin (p+1) → K[X])
    (i : ℕ) (j : Fin (p+1)) (h : 2*j.val ≤ i) :
    (PowerSeries.coeff i (branchSeriesMap K a (originalGraphExpandedPolynomial K p rows))).coeff j.val =
      PowerSeries.coeff (i-2*j.val) (translateYToSeries K a (rows j)) := by
  rw [branchSeriesCoeff_of_graphRows,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [ite_eq_left h,Polynomial.coeff_monomial,Finsupp.single_eq_same]
  · intro k _ hk
    have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
    by_cases hk' : 2*k.val ≤ i
    · simp only [ite_eq_left hk',Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right hne]
    · simp only [ite_eq_right hk',Polynomial.coeff_zero]

theorem branchSeriesGraphRows_vanish_below_of_weight (a : K) (p t : ℕ) (rows : Fin (p+1) → K[X])
    (h : (PowerSeries.X : BranchSeries K)^t ∣
      branchSeriesMap K a (originalGraphExpandedPolynomial K p rows)) :
    ∀ (j : Fin (p+1)) (m : ℕ), m+2*j.val < t →
      PowerSeries.coeff m (translateYToSeries K a (rows j)) = 0 := by
  intro j m hj
  have hz := PowerSeries.X_pow_dvd_iff.mp h (m+2*j.val) hj
  have h₂ : 2*j.val ≤ m+2*j.val := Nat.le_add_left _ _
  have hc := branchSeriesCoeff_of_graphRows_nth_row K a p rows (m+2*j.val) j h₂
  rw [hz,Polynomial.coeff_zero,Nat.add_sub_cancel] at hc
  exact hc.symm

end EPIPaperI.CobleWBranchSeries
