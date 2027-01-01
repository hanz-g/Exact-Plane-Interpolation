import EPIPaperICobleWBranchGraphRowMarkedDivisibility
import EPICobleOppositeActualFormalSquareRoot
import EPIPaperICobleWeightedCartierLift
import Mathlib.RingTheory.Ideal.BigOperators

/-! The exact local (13.5) coordinate ring K[[ζ]][e], with y=ψ+e and
z=a²+ζ. The literal graph row orders imply the weight condition after
this substitution. This is a polynomial evaluation hom, not an
unjustified substitution of one formal two-variable series into another. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open Polynomial EPIPaperI.CobleWeightedCartierLift
open EPI.CobleOppositeActualFormalSquareRoot
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K]
abbrev ShiftRing := Polynomial (PowerSeries K)

def completedShiftY (a : K) : ShiftRing K :=
  Polynomial.X + Polynomial.C (formalRoot a)

def completedShiftYMap (a : K) : K[X] →+* ShiftRing K :=
  Polynomial.eval₂RingHom (Polynomial.C.comp PowerSeries.C) (completedShiftY K a)

def completedShiftMap (a : K) : WChartRing K →+* ShiftRing K :=
  Polynomial.eval₂RingHom (completedShiftYMap K a)
    (Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X))

omit [CharZero K] in
theorem completed_shift_Y_minus_a (a : K) :
    completedShiftYMap K a (Polynomial.X-Polynomial.C a) =
      Polynomial.X+Polynomial.C (formalRoot a-PowerSeries.C a) := by
  rw [map_sub]
  change Polynomial.X.eval₂ (Polynomial.C.comp PowerSeries.C) (completedShiftY K a) -
    (Polynomial.C a).eval₂ (Polynomial.C.comp PowerSeries.C) (completedShiftY K a) = _
  rw [Polynomial.eval₂_X,Polynomial.eval₂_C,RingHom.comp_apply]
  unfold completedShiftY
  rw [map_sub]
  ring

theorem completed_shift_graph_factor (a : K) (ha : a ≠ 0) :
    completedShiftMap K a (Z K-(Y K)^2) =
      -Polynomial.X*(Polynomial.X+Polynomial.C (2*formalRoot a)) := by
  rw [map_sub,map_pow]
  change (Polynomial.X : WChartRing K).eval₂ (completedShiftYMap K a)
      (Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X)) -
    ((Polynomial.C (Polynomial.X : K[X])).eval₂ (completedShiftYMap K a)
      (Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X)))^2 = _
  rw [Polynomial.eval₂_X,Polynomial.eval₂_C]
  change Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X) -
    (Polynomial.X.eval₂ (Polynomial.C.comp PowerSeries.C) (completedShiftY K a))^2 = _
  rw [Polynomial.eval₂_X,← formalRoot_square a ha,map_pow,map_mul,map_ofNat]
  unfold completedShiftY
  ring

omit [CharZero K] in
theorem completed_shift_Y_minus_a_weight (a : K) :
    completedShiftYMap K a (Polynomial.X-Polynomial.C a) ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X 1 := by
  let x := (PowerSeries.X : PowerSeries K)
  let D := weightIdeal (Polynomial.C x) (Polynomial.X : ShiftRing K) 1
  have hd : x ∣ formalRoot a-PowerSeries.C a := by
    apply PowerSeries.X_dvd_iff.mpr
    rw [map_sub,formalRoot_constant,PowerSeries.constantCoeff_C,sub_self]
  obtain ⟨c,hc⟩ := hd
  rw [completed_shift_Y_minus_a,hc,map_mul]
  have hX : (Polynomial.X : ShiftRing K) ∈ D := by
    simpa only [pow_zero,pow_one,one_mul] using
      weight_monomial (Polynomial.C x) (Polynomial.X : ShiftRing K) 1 0 1 (by decide)
  have hC : Polynomial.C x ∈ D := by
    simpa only [pow_zero,pow_one,mul_one] using
      weight_monomial (Polynomial.C x) (Polynomial.X : ShiftRing K) 1 1 0 (by decide)
  exact D.add_mem hX (D.mul_mem_right _ hC)

theorem completed_shift_graph_factor_weight (a : K) (ha : a ≠ 0) :
    completedShiftMap K a (Z K-(Y K)^2) ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X 2 := by
  rw [completed_shift_graph_factor K a ha]
  let D := weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) (Polynomial.X : ShiftRing K) 2
  have hX : (Polynomial.X : ShiftRing K) ∈ D := by
    simpa only [pow_zero,pow_one,one_mul] using
      weight_monomial (Polynomial.C (PowerSeries.X : PowerSeries K))
        (Polynomial.X : ShiftRing K) 2 0 1 (by decide)
  exact D.mul_mem_right _ (D.neg_mem hX)

theorem actual_completed_shift_of_graph_row_orders
    (a : K) (ha : a ≠ 0) (p t : ℕ) (rows : Fin (p+1) → K[X])
    (hrows : ∀ j, (Polynomial.X-Polynomial.C a)^(t-2*j.val) ∣ rows j) :
    completedShiftMap K a (originalGraphExpandedPolynomial K p rows) ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X t := by
  let x := Polynomial.C (PowerSeries.X : PowerSeries K)
  let e := (Polynomial.X : ShiftRing K)
  rw [originalGraphExpandedPolynomial,map_sum]
  apply Ideal.sum_mem
  intro j _
  obtain ⟨r,hr⟩ := hrows j
  rw [map_mul,map_pow]
  have hrow : completedShiftMap K a (Polynomial.C (rows j)) ∈ weightIdeal x e (t-2*j.val) := by
    change (Polynomial.C (rows j)).eval₂ (completedShiftYMap K a)
      (Polynomial.C (PowerSeries.C (a^2)+PowerSeries.X)) ∈ _
    rw [Polynomial.eval₂_C]
    rw [hr,map_mul,map_pow]
    exact (weightIdeal x e _).mul_mem_right _
      (by simpa only [Nat.mul_one] using
        pow_mem_weight (completed_shift_Y_minus_a_weight K a) (t-2*j.val))
  have hg := pow_mem_weight (completed_shift_graph_factor_weight K a ha) j.val
  exact weight_antitone x e (by omega : t ≤ t-2*j.val+j.val*2) (mul_mem_weight hrow hg)

theorem actual_completed_shift_weight_of_branch_series
    (a : K) (ha : a ≠ 0) (p t : ℕ) (rows : Fin (p+1) → K[X])
    (h : (PowerSeries.X : BranchSeries K)^t ∣
      branchSeriesMap K a (originalGraphExpandedPolynomial K p rows)) :
    completedShiftMap K a (originalGraphExpandedPolynomial K p rows) ∈
      weightIdeal (Polynomial.C (PowerSeries.X : PowerSeries K)) Polynomial.X t :=
  actual_completed_shift_of_graph_row_orders K a ha p t rows
    (branchGraphRows_dvd_at_actual_branch K a p t rows h)

end EPIPaperI.CobleWBranchSeries
