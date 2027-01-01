import EPIPaperISexticOriginalCobleWeightedPairFrameScalarArithmetic

/-! The exact scalar arithmetic converting the true old normalized
weighted coefficient into the paper's paired branch row. The physical
sixth-power α, cubic C, old-normal inverse factor and the horizontal
plane-frame correction are retained until cancellation. Geometry must
supply the displayed calibrated coefficient equality on both branches. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem physical_weighted_pair_scalar_numerator
    (H x R κ raw c : K) (d q t k varpi : ℕ) (hH : H ≠ 0) (hR : R ≠ 0)
    (hκ : κ ≠ 0) (hd : d = 6*q+varpi) (hk : 2*k ≤ t)
    (hCal : c = (H^6)^q * (((H^6)*(κ*R/H^3)^2)⁻¹)^k * raw) :
    H^d * raw * (x*R)^(t-2*k) =
      c * κ^(2*k) * (x^(t-2*k) * H^varpi * R^t) := by
  have hAC : H^6*(κ*R/H^3)^2 = (κ*R)^2 := by
    field_simp [hH]
  have hα : (H^6)^q = H^(6*q) := (pow_mul H 6 q).symm
  have hInv : (((κ*R)^2)⁻¹)^k = ((κ*R)^(2*k))⁻¹ := by
    rw [inv_pow, ← pow_mul]
  have hN : c = H^(6*q)*raw / (κ*R)^(2*k) := by
    rw [hCal,hAC,hα,hInv,div_eq_mul_inv]
    ring
  have hZ : (κ*R)^(2*k) ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ hR)
  have hRaw : H^(6*q)*raw = c*(κ*R)^(2*k) := ((eq_div_iff hZ).mp hN).symm
  have hPow : R^(2*k)*R^(t-2*k) = R^t := by
    rw [← pow_add,show 2*k+(t-2*k)=t by omega]
  calc
    _ = (H^(6*q)*raw)*H^varpi*(x*R)^(t-2*k) := by rw [hd,pow_add]; ring
    _ = c*κ^(2*k)*(x^(t-2*k)*H^varpi*(R^(2*k)*R^(t-2*k))) := by
      rw [hRaw]
      simp only [mul_pow]
      ring
    _ = _ := by rw [hPow]

variable [CharZero K] [IsAlgClosed K]
private abbrev a (b : Bool) (i : ActualE0PairIndex) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev Q (i : ActualE0PairIndex) := originalCobleCubicSelectedPairFactor K i
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i
private abbrev H (b : Bool) (i : ActualE0PairIndex) := paramPolynomial (RingHom.id K) (a K b i) (formA K)

def originalCoblePhysicalNormalizedPairCoefficient
    (i : ActualE0PairIndex) (b : Bool) (d t k varpi : ℕ) (raw : K) : K :=
  (H K b i)^d * raw * ((P K).derivative.eval (a K b i))^(t-2*k) /
    originalCobleWeightedPairDenominator K i b t varpi

theorem original_Coble_physical_normalized_pair_coefficient_eq_scalar
    (i : ActualE0PairIndex) (b : Bool) (d q t k varpi : ℕ)
    (κ raw c : K) (hκ : κ ≠ 0) (hd : d = 6*q+varpi) (hk : 2*k ≤ t)
    (hCal : c = ((H K b i)^6)^q *
      ((((H K b i)^6) * (κ*(R K i).eval (a K b i)/(H K b i)^3)^2)⁻¹)^k * raw) :
    originalCoblePhysicalNormalizedPairCoefficient K i b d t k varpi raw =
      c*κ^(2*k)*(originalCobleWeightedPairNumerator K i b t k varpi /
        originalCobleWeightedPairDenominator K i b t varpi) := by
  let x := (Q K i).derivative.eval (a K b i)
  let y := (R K i).eval (a K b i)
  let h := H K b i
  have hp := original_Coble_P20_derivative_own_other_product K i b
  have hy : y ≠ 0 := by
    intro hz
    apply originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K (b,i)
    exact hp.trans (by change x*y = 0; rw [hz,mul_zero])
  have ha : IsUnit (a K b i) := isUnit_iff_ne_zero.mpr
    (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (b,i))
  have hh : h ≠ 0 := (unitA (RingHom.id K) ha).ne_zero
  have hN := physical_weighted_pair_scalar_numerator K h x y κ raw c d q t k varpi hh hy hκ hd hk hCal
  unfold originalCoblePhysicalNormalizedPairCoefficient originalCobleWeightedPairNumerator
  rw [hp]
  change (h^d*raw*(x*y)^(t-2*k))/originalCobleWeightedPairDenominator K i b t varpi =
    c*κ^(2*k)*((x^(t-2*k)*h^varpi*y^t)/originalCobleWeightedPairDenominator K i b t varpi)
  rw [hN]
  simp only [div_eq_mul_inv]
  ring

theorem original_Coble_physical_pair_calibration_gives_equal_normalized_coefficients
    (i : ActualE0PairIndex) (d q t k varpi : ℕ) (κ c : K) (raw : Bool → K)
    (hκ : κ ≠ 0) (hd : d = 6*q+varpi) (hk : 2*k ≤ t)
    (hCal : ∀ b, c = ((H K b i)^6)^q *
      ((((H K b i)^6) * (κ*(R K i).eval (a K b i)/(H K b i)^3)^2)⁻¹)^k * raw b) :
    originalCoblePhysicalNormalizedPairCoefficient K i false d t k varpi (raw false) =
      originalCoblePhysicalNormalizedPairCoefficient K i true d t k varpi (raw true) := by
  rw [original_Coble_physical_normalized_pair_coefficient_eq_scalar K i false d q t k varpi κ (raw false) c hκ hd hk (hCal false),
    original_Coble_physical_normalized_pair_coefficient_eq_scalar K i true d q t k varpi κ (raw true) c hκ hd hk (hCal true),
    original_Coble_weighted_pair_frame_normalized_scalars_equal K i t k varpi hk]

end EPIPaperISexticProj.E0AlgebraicSpecialization
