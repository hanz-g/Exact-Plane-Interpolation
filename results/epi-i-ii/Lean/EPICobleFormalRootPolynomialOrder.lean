import EPICobleOppositeActualFormalSquareRoot
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.GroupWithZero.Divisibility

/-! The same actual formal root ψ is a simple coordinate at a.
Order of a polynomial in ψ−a equals its root multiplicity at a.
This enables the reverse local transfer of (13.5), rather than
assuming generic formal substitution is surjective. -/
noncomputable section
namespace EPI.CobleOppositeActualFormalSquareRoot
open Polynomial
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem formal_root_plus_a_unit (a : K) (ha : a ≠ 0) :
    IsUnit (formalRoot a+PowerSeries.C a) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [map_add,formalRoot_constant,PowerSeries.constantCoeff_C,← two_mul]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero ha)

theorem formal_root_minus_a_uniformizer (a : K) (ha : a ≠ 0) :
    ∃ u : (PowerSeries K)ˣ, formalRoot a-PowerSeries.C a = PowerSeries.X*(u : PowerSeries K) := by
  obtain ⟨u,hu⟩ := formal_root_plus_a_unit a ha
  refine ⟨u⁻¹,?_⟩
  have hp : (formalRoot a-PowerSeries.C a)*(formalRoot a+PowerSeries.C a) = PowerSeries.X := by
    calc
      _ = (formalRoot a)^2-(PowerSeries.C a)^2 := by ring
      _ = _ := by rw [formalRoot_square a ha,← map_pow,add_sub_cancel_left]
  rw [← hu] at hp
  calc
    _ = ((formalRoot a-PowerSeries.C a)*(u : PowerSeries K)) * ↑u⁻¹ := by
      rw [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    _ = _ := by rw [hp]

omit [CharZero K] in
theorem formal_root_polynomial_constantCoeff (a : K) (P : K[X]) :
    PowerSeries.constantCoeff (P.eval₂ PowerSeries.C (formalRoot a)) = P.eval a := by
  rw [Polynomial.hom_eval₂,formalRoot_constant]
  have h : (PowerSeries.constantCoeff (R := K)).comp PowerSeries.C = RingHom.id K := by
    ext r
    exact PowerSeries.constantCoeff_C r
  rw [h,Polynomial.eval₂_id]

theorem formal_root_polynomial_order_exact (a : K) (ha : a ≠ 0)
    (P : K[X]) (n : ℕ) :
    (PowerSeries.X : PowerSeries K)^n ∣ P.eval₂ PowerSeries.C (formalRoot a) ↔
      (Polynomial.X-Polynomial.C a)^n ∣ P := by
  obtain ⟨u,hu⟩ := formal_root_minus_a_uniformizer a ha
  let E := Polynomial.eval₂RingHom PowerSeries.C (formalRoot a)
  have hE : E (Polynomial.X-Polynomial.C a) = PowerSeries.X*(u : PowerSeries K) := by
    change (Polynomial.X-Polynomial.C a).eval₂ PowerSeries.C (formalRoot a) = _
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C,hu]
  change (PowerSeries.X : PowerSeries K)^n ∣ E P ↔ _
  constructor
  · intro hn
    by_cases hzero : P = 0
    · rw [hzero]; exact dvd_zero _
    let r := P.rootMultiplicity a
    obtain ⟨Q,hQ,hnQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hzero a
    have hq : Q.eval a ≠ 0 := by
      intro he
      exact hnQ (Polynomial.dvd_iff_isRoot.mpr he)
    have hunit : IsUnit (E Q) := by
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      rw [show PowerSeries.constantCoeff (E Q) = Q.eval a from formal_root_polynomial_constantCoeff a Q]
      exact isUnit_iff_ne_zero.mpr hq
    obtain ⟨v,hv⟩ := hunit
    have hF : E P = (PowerSeries.X : PowerSeries K)^r * (↑(u^r*v) : PowerSeries K) := by
      rw [show P = (Polynomial.X-Polynomial.C a)^r*Q from hQ,map_mul,map_pow,hE,mul_pow,← hv,
        Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc]
    rw [hF] at hn
    have hD := dvd_mul_of_dvd_left hn (↑((u^r*v)⁻¹) : PowerSeries K)
    rw [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] at hD
    have hX : ¬ IsUnit (PowerSeries.X : PowerSeries K) := by
      rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X]
      exact not_isUnit_zero
    have hr : n ≤ r := (pow_dvd_pow_iff PowerSeries.X_ne_zero hX).mp hD
    exact (Polynomial.le_rootMultiplicity_iff hzero).mp hr
  · rintro ⟨Q,hQ⟩
    refine ⟨(u : PowerSeries K)^n*E Q,?_⟩
    rw [hQ,map_mul,map_pow,hE,mul_pow,mul_assoc]

end EPI.CobleOppositeActualFormalSquareRoot
