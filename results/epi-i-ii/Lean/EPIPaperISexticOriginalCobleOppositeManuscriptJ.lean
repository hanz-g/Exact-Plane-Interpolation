import EPIPaperISexticOriginalCobleOppositeBranchLeadingCoefficient
import EPIPaperISexticOriginalCobleOppositeLocalBranchFactors

/-! Literal manuscript J_a: signed determinant factor and Φ₀(a)^ϖ
are removed from the same leading branch coefficient using proven
nonzero factors. This is the original normalized row, not only an
up-to-scalar or order comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable EPI.CobleOppositeActualFormalSquareRoot
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem normalized_signed_leading_polynomial
    (d m H : K) (hd : d ≠ 0) (hm : m ≠ 0) (hH : H ≠ 0)
    (h t varpi : ℕ) (u₀ : ℤ) (ht : (t : ℤ)+u₀=2*(h : ℤ))
    (L N : K[X]) (he : (Polynomial.C (d*m))^u₀.toNat*L =
      (Polynomial.C (d*m))^(-u₀).toNat*(Polynomial.C (d^(2*h))*N)) :
    Polynomial.C ((d^t*H^varpi)⁻¹)*L =
      Polynomial.C (m^(-u₀).toNat/(m^u₀.toNat*H^varpi))*N := by
  let s := u₀.toNat
  let r := (-u₀).toNat
  have htn : t+s=2*h+r := by dsimp only [s,r]; omega
  have hDexp : d^t*d^s=d^(2*h)*d^r :=
    (pow_add d t s).symm.trans ((congrArg (fun n : ℕ => d^n) htn).trans (pow_add d (2*h) r))
  have hDmul : (d^t)⁻¹*(d^(2*h)*d^r)=d^s := by
    rw [← hDexp,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hd),one_mul]
  have hMmul : m^s*(m^r/(m^s*H^varpi)) = (H^varpi)⁻¹*m^r := by
    field_simp [hm,hH]
  have hInv : (d^t*H^varpi)⁻¹ = (d^t)⁻¹*(H^varpi)⁻¹ := by
    field_simp [hd,hH]
  have hField : (d^t*H^varpi)⁻¹*(d*m)^r*d^(2*h) =
      (d*m)^s*(m^r/(m^s*H^varpi)) := by
    calc
      _ = (d^t)⁻¹*(d^(2*h)*d^r)*((H^varpi)⁻¹*m^r) := by rw [hInv,mul_pow]; ring
      _ = d^s*((H^varpi)⁻¹*m^r) := congrArg (·*((H^varpi)⁻¹*m^r)) hDmul
      _ = d^s*(m^s*(m^r/(m^s*H^varpi))) := congrArg (d^s*·) hMmul.symm
      _ = _ := by rw [mul_pow]; ring
  have hNZ : (Polynomial.C (d*m) : K[X])^s ≠ 0 :=
    pow_ne_zero _ (Polynomial.C_ne_zero.mpr (mul_ne_zero hd hm))
  apply mul_left_cancel₀ hNZ
  calc
    _ = Polynomial.C ((d^t*H^varpi)⁻¹)*((Polynomial.C (d*m))^s*L) := by ring
    _ = Polynomial.C ((d^t*H^varpi)⁻¹)*((Polynomial.C (d*m))^r*(Polynomial.C (d^(2*h))*N)) :=
      congrArg (Polynomial.C ((d^t*H^varpi)⁻¹)*·) he
    _ = Polynomial.C ((d^t*H^varpi)⁻¹*(d*m)^r*d^(2*h))*N := by
      simp only [map_mul,map_pow]
      ring
    _ = Polynomial.C ((d*m)^s*(m^r/(m^s*H^varpi)))*N :=
      congrArg (fun z : K => Polynomial.C z*N) hField
    _ = _ := by simp only [map_mul,map_pow]; ring

variable [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev H (i : ActualE0BranchIndex) := paramPolynomial (RingHom.id K) (a K i) (formA K)

theorem original_Coble_P20_eval_opposite_ne_zero (i : ActualE0BranchIndex) :
    (P K).eval (-a K i) ≠ 0 := by
  let x := a K i
  let ψ := formalRoot x
  have hu : IsUnit ((P K).eval₂ PowerSeries.C (-ψ)) :=
    (originalCobleOppositeLocalBranchFactors K i).2.2.2
  have hC : PowerSeries.constantCoeff ((P K).eval₂ PowerSeries.C (-ψ)) = (P K).eval (-x) := by
    rw [Polynomial.hom_eval₂,map_neg,formalRoot_constant]
    have h : (PowerSeries.constantCoeff (R := K)).comp PowerSeries.C = RingHom.id K := by
      ext z
      exact PowerSeries.constantCoeff_C z
    rw [h,Polynomial.eval₂_id]
  exact hC ▸ (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero

theorem original_Coble_actual_13_5_manuscript_J_readback
    (i : ActualE0BranchIndex) (F G : WChartRing K) (h q p t varpi : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)+u₀=2*(h : ℤ))
    (hFq : F.natDegree ≤ q) (hFh : ∀ k, (F.coeff k).natDegree ≤ h)
    (hWeight : (branchParameter K)^t ∣ branchSeriesMap K (a K i) F)
    (hTransform : originalCobleOppositeFractionTransform K h u₀
      (originalCobleWPolynomialBinaryForm K G h p) = originalCobleWPolynomialBinaryForm K F h q) :
    Polynomial.C ((((P K).derivative.eval (a K i))^t*(H K i)^varpi)⁻¹) *
      PowerSeries.coeff t (branchSeriesMap K (a K i) F) =
      originalCobleOppositeManuscriptJPolynomial K i G h p varpi u₀ := by
  let d := (P K).derivative.eval (a K i)
  let m := (P K).eval (-a K i)
  have hd : d ≠ 0 := originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K i
  have hm : m ≠ 0 := original_Coble_P20_eval_opposite_ne_zero K i
  have ha : IsUnit (a K i) := isUnit_iff_ne_zero.mpr (originalCobleOppositeBranchParameter_ne_zero K i)
  have hh : H K i ≠ 0 := (unitA (RingHom.id K) ha).ne_zero
  exact normalized_signed_leading_polynomial K d m (H K i) hd hm hh h t varpi u₀ ht
    (PowerSeries.coeff t (branchSeriesMap K (a K i) F))
    (originalCobleOppositeBranchRowNumerator K i G h p)
    (original_Coble_actual_13_5_signed_leading_coefficient K i F G h q p t u₀ ht hFq hFh hWeight hTransform)

theorem original_Coble_opposite_manuscript_J_signed_formula
    (i : ActualE0BranchIndex) (G : WChartRing K) (h p varpi : ℕ) (u₀ : ℤ) :
    originalCobleOppositeManuscriptJPolynomial K i G h p varpi u₀ =
      Polynomial.C ((((P K).eval (-a K i))^u₀*(H K i)^varpi)⁻¹) *
        originalCobleOppositeBranchRowNumerator K i G h p := by
  let m := (P K).eval (-a K i)
  let A := H K i
  have hm : m ≠ 0 := original_Coble_P20_eval_opposite_ne_zero K i
  have ha : IsUnit (a K i) := isUnit_iff_ne_zero.mpr (originalCobleOppositeBranchParameter_ne_zero K i)
  have hA : A ≠ 0 := (unitA (RingHom.id K) ha).ne_zero
  have hz : m^u₀ ≠ 0 := zpow_ne_zero _ hm
  have hM : m^u₀.toNat*m^(-u₀) = m^(-u₀).toNat := by
    calc
      _ = m^((u₀.toNat : ℤ)+(-u₀)) := by rw [zpow_add₀ hm,zpow_natCast]
      _ = _ := by rw [show (u₀.toNat : ℤ)+(-u₀)=(((-u₀).toNat : ℕ) : ℤ) by omega,zpow_natCast]
  have hR : m^(-u₀).toNat/(m^u₀.toNat*A^varpi) = (m^u₀*A^varpi)⁻¹ := by
    rw [← hM,zpow_neg]
    field_simp [hm,hA,hz]
  exact congrArg (fun z : K => Polynomial.C z*originalCobleOppositeBranchRowNumerator K i G h p) hR

end EPIPaperISexticProj.E0AlgebraicSpecialization
