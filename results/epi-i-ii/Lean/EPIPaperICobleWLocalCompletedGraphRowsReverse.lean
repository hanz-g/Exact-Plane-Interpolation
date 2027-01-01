import EPIPaperICobleWLocalCompletedShiftWeight
import EPICobleWeightedPolynomialCoefficientIdeal
import EPICobleFormalRootPolynomialOrder

/-! Converse local order transfer in the literal completed graph
coordinate. Read the e^j coefficient triangularly. Earlier graph
rows contribute only at the required ζ-order and later rows are zero.
The diagonal is a unit (-2ψ)^j times the actual polynomial at ψ. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open Polynomial EPIPaperI.CobleWeightedCartierLift
open EPI.CobleOppositeActualFormalSquareRoot EPI.CobleWeightedPolynomialCoefficientIdeal
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K]

def shiftedGraphSummand (a : K) (p : K[X]) (j : ℕ) : ShiftRing K :=
  completedShiftMap K a (Polynomial.C p * (Z K-(Y K)^2)^j)

theorem shifted_graph_summand_weight (a : K) (ha : a ≠ 0)
    (p : K[X]) (j t : ℕ) (hp : (Polynomial.X-Polynomial.C a)^(t-2*j) ∣ p) :
    shiftedGraphSummand K a p j ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X t := by
  let x := Polynomial.C (PowerSeries.X : PowerSeries K)
  let e := (Polynomial.X : ShiftRing K)
  unfold shiftedGraphSummand
  rw [map_mul,map_pow]
  obtain ⟨r,hr⟩ := hp
  have hrow : completedShiftMap K a (Polynomial.C p) ∈ weightIdeal x e (t-2*j) := by
    change (Polynomial.C p).eval₂ (completedShiftYMap K a)
      (Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X)) ∈ _
    rw [Polynomial.eval₂_C,hr,map_mul,map_pow]
    exact (weightIdeal x e _).mul_mem_right _
      (by simpa only [Nat.mul_one] using
        pow_mem_weight (completed_shift_Y_minus_a_weight K a) (t-2*j))
  have hg := pow_mem_weight (completed_shift_graph_factor_weight K a ha) j
  exact weight_antitone x e (by omega : t ≤ t-2*j+j*2) (mul_mem_weight hrow hg)

theorem shifted_graph_summand_e_factor (a : K) (ha : a ≠ 0)
    (p : K[X]) (j : ℕ) :
    shiftedGraphSummand K a p j =
      Polynomial.X^j*(completedShiftYMap K a p*
        (-(Polynomial.X+Polynomial.C (2*formalRoot a)))^j) := by
  unfold shiftedGraphSummand
  rw [map_mul,map_pow,completed_shift_graph_factor K a ha]
  change (Polynomial.C p).eval₂ (completedShiftYMap K a)
    (Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X)) * _ = _
  rw [Polynomial.eval₂_C,show (-Polynomial.X)*(Polynomial.X+Polynomial.C (2*formalRoot a)) =
      Polynomial.X*(-(Polynomial.X+Polynomial.C (2*formalRoot a))) by ring,mul_pow]
  ac_rfl

omit [CharZero K] in
theorem completed_shift_Y_constant (a : K) (p : K[X]) :
    Polynomial.constantCoeff (completedShiftYMap K a p) =
      p.eval₂ PowerSeries.C (formalRoot a) := by
  change Polynomial.constantCoeff (p.eval₂ (Polynomial.C.comp PowerSeries.C) (completedShiftY K a)) = _
  rw [Polynomial.hom_eval₂]
  have h : (Polynomial.constantCoeff (R := PowerSeries K)).comp (Polynomial.C.comp PowerSeries.C) =
      PowerSeries.C := by
    apply RingHom.ext
    intro b
    change (Polynomial.C (PowerSeries.C b) : ShiftRing K).coeff 0 = PowerSeries.C b
    exact Polynomial.coeff_C_zero
  have hY : Polynomial.constantCoeff (completedShiftY K a) = formalRoot a := by
    unfold completedShiftY
    rw [map_add]
    change (Polynomial.X : ShiftRing K).coeff 0 + (Polynomial.C (formalRoot a)).coeff 0 = _
    rw [Polynomial.coeff_X_zero,Polynomial.coeff_C_zero,zero_add]
  rw [h,hY]

theorem shifted_graph_summand_diagonal (a : K) (ha : a ≠ 0)
    (p : K[X]) (j : ℕ) :
    (shiftedGraphSummand K a p j).coeff j =
      (p.eval₂ PowerSeries.C (formalRoot a))*(-(2*formalRoot a))^j := by
  rw [shifted_graph_summand_e_factor K a ha,Polynomial.coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self]
  change Polynomial.constantCoeff (completedShiftYMap K a p*
    (-(Polynomial.X+Polynomial.C (2*formalRoot a)))^j) = _
  rw [map_mul,map_pow,map_neg,map_add,completed_shift_Y_constant]
  change _ * (-((Polynomial.X : ShiftRing K).coeff 0 +
    (Polynomial.C (2*formalRoot a)).coeff 0))^j = _
  rw [Polynomial.coeff_X_zero,Polynomial.coeff_C_zero,zero_add]

theorem shifted_graph_summand_above_zero (a : K) (ha : a ≠ 0)
    (p : K[X]) (j k : ℕ) (hjk : j < k) :
    (shiftedGraphSummand K a p k).coeff j = 0 := by
  rw [shifted_graph_summand_e_factor K a ha,Polynomial.coeff_X_pow_mul',
    ite_eq_right (Nat.not_le.mpr hjk)]

theorem completed_shift_weight_implies_original_graph_row_orders
    (a : K) (ha : a ≠ 0) (p t : ℕ) (rows : Fin (p+1) → K[X])
    (hW : completedShiftMap K a (originalGraphExpandedPolynomial K p rows) ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X t) :
    ∀ j : Fin (p+1), (Polynomial.X-Polynomial.C a)^(t-2*j.val) ∣ rows j := by
  let ζ := (PowerSeries.X : PowerSeries K)
  let term (k : Fin (p+1)) := shiftedGraphSummand K a (rows k) k.val
  have hsum : completedShiftMap K a (originalGraphExpandedPolynomial K p rows) = ∑ k, term k := by
    rw [originalGraphExpandedPolynomial,map_sum]
    exact Finset.sum_congr rfl (fun k _ => rfl)
  have hp := (weighted_polynomial_coefficients_iff ζ t _).mp hW
  have hψ : IsUnit (formalRoot a) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [formalRoot_constant]
    exact isUnit_iff_ne_zero.mpr ha
  have h₂ : IsUnit (2 : PowerSeries K) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_ofNat]
    exact isUnit_iff_ne_zero.mpr two_ne_zero
  have hu : IsUnit (-(2*formalRoot a)) := (h₂.mul hψ).neg
  have hAll (j : ℕ) : ∀ hj : j < p+1, (Polynomial.X-Polynomial.C a)^(t-2*j) ∣ rows ⟨j,hj⟩ := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      let J : Fin (p+1) := ⟨j,hj⟩
      have hC := hp j
      rw [hsum,Polynomial.finsetSum_coeff] at hC
      have hErase : ζ^(t-2*j) ∣ ∑ k ∈ Finset.univ.erase J, (term k).coeff j := by
        apply Finset.dvd_sum
        intro k hk
        have hne : k.val ≠ j := fun he => (Finset.mem_erase.mp hk).1 (Fin.ext he)
        by_cases hkj : k.val < j
        · have hW' := shifted_graph_summand_weight K a ha (rows k) k.val t (ih k.val hkj k.isLt)
          exact (weighted_polynomial_coefficients_iff ζ t _).mp hW' j
        · have hjk : j < k.val := by omega
          rw [show (term k).coeff j = 0 from shifted_graph_summand_above_zero K a ha (rows k) j k.val hjk]
          exact dvd_zero _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ J)] at hC
      have hD : ζ^(t-2*j) ∣ (term J).coeff j := by
        simpa only [add_sub_cancel_left] using dvd_sub hC hErase
      rw [show (term J).coeff j = (rows J).eval₂ PowerSeries.C (formalRoot a)*(-(2*formalRoot a))^j from
          shifted_graph_summand_diagonal K a ha (rows J) j] at hD
      obtain ⟨r,hr⟩ := (hu.pow j).exists_right_inv
      have h' := dvd_mul_of_dvd_left hD r
      rw [mul_assoc,hr,mul_one] at h'
      exact (formal_root_polynomial_order_exact a ha (rows J) (t-2*j)).mp h'
  intro j
  exact hAll j.val j.isLt

end EPIPaperI.CobleWBranchSeries
