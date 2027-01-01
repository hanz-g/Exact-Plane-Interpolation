import EPIPaperIActualTwistedCharacterSpecialization
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! The actual prescribed character graph in §7.5: u=π^h,v=π^(m−h), whose horizontal closure on
the regular cyclic chart is x^(m−h)=w^h. The local equation is a genuine character and its
principal ideal is saturated by the actual base parameter. -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp
variable {K : Type*} [Field K]

theorem cyclic_X (ξ : K) (i : Fin 2) :
    cyclicAction ξ (MvPowerSeries.X i) = cyclicScalars ξ i • MvPowerSeries.X i := by
  calc
    cyclicAction ξ (MvPowerSeries.X i) =
        MvPowerSeries.rescaleAlgHom (cyclicScalars ξ) (MvPowerSeries.X i) :=
      (MvPowerSeries.rescaleAlgHom_apply (cyclicScalars ξ) _).symm
    _ = cyclicScalars ξ i • MvPowerSeries.X i :=
      by rw [MvPowerSeries.rescaleAlgHom, MvPowerSeries.substAlgHom_X]
         rfl

private theorem branch00 :
    branch K 0 (MvPowerSeries.X 0) = PowerSeries.X :=
  MvPowerSeries.killCompl_X (R:=K) (e:=branchEmbedding 0) ()
private theorem branch11 :
    branch K 1 (MvPowerSeries.X 1) = PowerSeries.X :=
  MvPowerSeries.killCompl_X (R:=K) (e:=branchEmbedding 1) ()
private theorem branch01 :
    branch K 0 (MvPowerSeries.X 1) = 0 := by
  apply MvPowerSeries.killCompl_X_eq_zero
  rintro ⟨i,hi⟩
  exact zero_ne_one hi
private theorem branch10 :
    branch K 1 (MvPowerSeries.X 0) = 0 := by
  apply MvPowerSeries.killCompl_X_eq_zero
  rintro ⟨i,hi⟩
  exact one_ne_zero hi

private theorem x0_ne_zero :
    (MvPowerSeries.X (0 : Fin 2) : CompletedChart K) ≠ 0 := by
  intro e
  have e' := congrArg (branch K 0) e
  rw [branch00,map_zero] at e'
  exact PowerSeries.X_ne_zero e'
private theorem x1_ne_zero :
    (MvPowerSeries.X (1 : Fin 2) : CompletedChart K) ≠ 0 := by
  intro e
  have e' := congrArg (branch K 1) e
  rw [branch11,map_zero] at e'
  exact PowerSeries.X_ne_zero e'

theorem X0_dvd_of_branch1_zero (f : CompletedChart K)
    (hf : branch K 1 f = 0) : MvPowerSeries.X 0 ∣ f := by
  apply MvPowerSeries.X_dvd_iff.mpr
  intro d hd
  have e : d = Finsupp.single 1 (d 1) := by
    ext i
    fin_cases i <;> simp [hd]
  rw [e, ← branch_coeff,hf,map_zero]

theorem X1_dvd_of_branch0_zero (f : CompletedChart K)
    (hf : branch K 0 f = 0) : MvPowerSeries.X 1 ∣ f := by
  apply MvPowerSeries.X_dvd_iff.mpr
  intro d hd
  have e : d = Finsupp.single 0 (d 0) := by
    ext i
    fin_cases i <;> simp [hd]
  rw [e, ← branch_coeff,hf,map_zero]

def graphEquation (K : Type*) [Field K] (m h : ℕ) : CompletedChart K :=
  MvPowerSeries.X 0 ^ (m-h) - MvPowerSeries.X 1 ^ h

theorem graphEquation_factor_left (m h : ℕ) (hh : h ≤ m) :
    (MvPowerSeries.X (0 : Fin 2) : CompletedChart K)^m - (parameter K)^h =
      (MvPowerSeries.X 0)^h * graphEquation K m h := by
  rw [graphEquation, mul_sub, ← pow_add, Nat.add_sub_of_le hh, parameter, mul_pow]

theorem graphEquation_factor_right (m h : ℕ) (hh : h ≤ m) :
    (MvPowerSeries.X (1 : Fin 2) : CompletedChart K)^m - (parameter K)^(m-h) =
      -((MvPowerSeries.X 1)^(m-h)) * graphEquation K m h := by
  rw [graphEquation, neg_mul, mul_sub, ← pow_add (MvPowerSeries.X 1 : CompletedChart K),
    Nat.sub_add_cancel hh, parameter, mul_pow, mul_comm (MvPowerSeries.X 1 ^ (m-h)),
    neg_sub]

theorem graphEquation_character {ξ : K} (m h : ℕ) (hh : h ≤ m)
    (hξ : IsPrimitiveRoot ξ m) (hm : m ≠ 0) :
    cyclicAction ξ (graphEquation K m h) =
      (ξ⁻¹)^h • graphEquation K m h := by
  have hn := hξ.ne_zero hm
  have he : ξ^(m-h) = (ξ⁻¹)^h := by
    apply mul_right_cancel₀ (pow_ne_zero h hn)
    rw [← pow_add, Nat.sub_add_cancel hh, hξ.pow_eq_one, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero h hn)]
  rw [graphEquation, map_sub, map_pow, map_pow, cyclic_X, cyclic_X]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cyclicScalars, ite_true, ite_eq_right h10,
    smul_pow, he, smul_sub]

theorem graphEquation_branch_values (m h : ℕ) (h0 : 0 < h) (hlt : h < m) :
    branch K 0 (graphEquation K m h) = PowerSeries.X^(m-h) ∧
      branch K 1 (graphEquation K m h) = -(PowerSeries.X^h) := by
  constructor
  · rw [graphEquation,map_sub,map_pow,map_pow,branch00,branch01,
      zero_pow h0.ne',sub_zero]
  · rw [graphEquation,map_sub,map_pow,map_pow,branch10,branch11,
      zero_pow (Nat.sub_pos_of_lt hlt).ne',zero_sub]

theorem graphEquation_nonzero (m h : ℕ) (h0 : 0 < h) (hlt : h < m) :
    graphEquation K m h ≠ 0 := by
  intro e
  have ee := (graphEquation_branch_values (K:=K) m h h0 hlt).1
  rw [e,map_zero] at ee
  exact pow_ne_zero _ PowerSeries.X_ne_zero ee.symm

theorem graphEquation_no_vertical_factors (m h : ℕ) (h0 : 0 < h) (hlt : h < m) :
    ¬ MvPowerSeries.X 0 ∣ graphEquation K m h ∧
      ¬ MvPowerSeries.X 1 ∣ graphEquation K m h := by
  obtain ⟨e0,e1⟩ := graphEquation_branch_values (K:=K) m h h0 hlt
  constructor
  · rintro ⟨g,hg⟩
    rw [hg,map_mul,branch10,zero_mul] at e1
    exact neg_ne_zero.mpr (pow_ne_zero _ PowerSeries.X_ne_zero) e1.symm
  · rintro ⟨g,hg⟩
    rw [hg,map_mul,branch01,zero_mul] at e0
    exact pow_ne_zero _ PowerSeries.X_ne_zero e0.symm

/-- The actual horizontal equation stays the same after removing the
base parameter: (graphEquation):(xw)=(graphEquation). -/
theorem graphEquation_parameter_saturated (m h : ℕ) (h0 : 0 < h) (hlt : h < m)
    (f : CompletedChart K) :
    graphEquation K m h ∣ parameter K * f ↔ graphEquation K m h ∣ f := by
  obtain ⟨e0,e1⟩ := graphEquation_branch_values (K:=K) m h h0 hlt
  constructor
  · rintro ⟨g,hg⟩
    have b1 := congrArg (branch K 1) hg
    rw [map_mul,map_mul,parameter_branch_zero,zero_mul,e1] at b1
    have g1zero : branch K 1 g = 0 := (mul_eq_zero.mp b1.symm).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero _ PowerSeries.X_ne_zero))
    obtain ⟨g1,hg1⟩ := X0_dvd_of_branch1_zero g g1zero
    have cancel0 : (MvPowerSeries.X (1 : Fin 2) : CompletedChart K)*f =
        graphEquation K m h * g1 := by
      apply mul_left_cancel₀ (x0_ne_zero (K:=K))
      calc
        MvPowerSeries.X 0 * (MvPowerSeries.X 1 * f) = parameter K * f := by
          rw [parameter,mul_assoc]
        _ = graphEquation K m h * g := hg
        _ = MvPowerSeries.X 0 * (graphEquation K m h * g1) := by
          rw [hg1]
          ac_rfl
    have b0 := congrArg (branch K 0) cancel0
    rw [map_mul,map_mul,branch01,zero_mul,e0] at b0
    have g0zero : branch K 0 g1 = 0 := (mul_eq_zero.mp b0.symm).resolve_left
      (pow_ne_zero _ PowerSeries.X_ne_zero)
    obtain ⟨g2,hg2⟩ := X1_dvd_of_branch0_zero g1 g0zero
    refine ⟨g2,?_⟩
    apply mul_left_cancel₀ (x1_ne_zero (K:=K))
    exact cancel0.trans (by rw [hg2]; ac_rfl)
  · rintro ⟨g,rfl⟩
    exact ⟨parameter K*g,by ac_rfl⟩

end
end EPI.Incidence.Coble.TwistedNode
