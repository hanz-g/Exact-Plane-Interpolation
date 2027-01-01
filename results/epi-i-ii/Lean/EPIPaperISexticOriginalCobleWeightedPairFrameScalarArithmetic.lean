import EPIPaperISexticOriginalCobleCubicPairProductCancellation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The last exact scalar cancellation of Paper I (13.4), for the literal paired branch labels,
actual Q_i, P20 and Φ₀. It is separate from proving that actual geometric frames produce this
scalar; both factors use the same pair, not unrelated units. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (b : Bool) (i : ActualE0PairIndex) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev Q (i : ActualE0PairIndex) := originalCobleCubicSelectedPairFactor K i
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev H (b : Bool) (i : ActualE0PairIndex) := paramPolynomial (RingHom.id K) (a K b i) (formA K)

theorem original_Coble_pair_factor_eval_zero (i : ActualE0PairIndex) (b : Bool) :
    (Q K i).eval (a K b i) = 0 := by
  cases b <;> simp [Q,a,originalCobleCubicSelectedPairFactor,Polynomial.eval_mul,Polynomial.eval_sub]

theorem original_Coble_pair_factor_derivative (i : ActualE0PairIndex) (b : Bool) :
    (Q K i).derivative.eval (a K b i) = a K b i - a K (!b) i := by
  cases b <;> simp [Q,a,originalCobleCubicSelectedPairFactor,Polynomial.derivative_mul,
    Polynomial.derivative_sub,Polynomial.eval_sub]

theorem original_Coble_pair_factor_derivative_nonzero (i : ActualE0PairIndex) (b : Bool) :
    (Q K i).derivative.eval (a K b i) ≠ 0 := by
  rw [original_Coble_pair_factor_derivative]
  apply sub_ne_zero.mpr
  intro h
  have h' : (b,i) = (!b,i) := twenty_squares K (congrArg (fun z : K => z^2) h)
  have he := congrArg Prod.fst h'
  cases b <;> cases he

theorem original_Coble_P20_derivative_own_other_product (i : ActualE0PairIndex) (b : Bool) :
    (P K).derivative.eval (a K b i) =
      (Q K i).derivative.eval (a K b i) * (R K i).eval (a K b i) := by
  rw [show P K = Q K i * R K i from originalCobleP20_split_same_pair_and_other_eighteen K i,
    Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    original_Coble_pair_factor_eval_zero,zero_mul,add_zero]

def originalCobleWeightedPairNumerator (i : ActualE0PairIndex) (b : Bool) (t k varpi : ℕ) : K :=
  ((Q K i).derivative.eval (a K b i))^(t-2*k) *
    (H K b i)^varpi * ((R K i).eval (a K b i))^t

def originalCobleWeightedPairDenominator (i : ActualE0PairIndex) (b : Bool) (t varpi : ℕ) : K :=
  ((P K).derivative.eval (a K b i))^t * (H K b i)^varpi

theorem original_Coble_weighted_pair_frame_scalar_normalization
    (i : ActualE0PairIndex) (b : Bool) (t k varpi : ℕ) (hk : 2*k ≤ t) :
    originalCobleWeightedPairNumerator K i b t k varpi /
      originalCobleWeightedPairDenominator K i b t varpi =
      (((Q K i).derivative.eval (a K b i))^(2*k))⁻¹ := by
  let x := (Q K i).derivative.eval (a K b i)
  let y := (R K i).eval (a K b i)
  let h := H K b i
  have hx : x ≠ 0 := original_Coble_pair_factor_derivative_nonzero K i b
  have hP := original_Coble_P20_derivative_own_other_product K i b
  have hy : y ≠ 0 := by
    intro he
    apply originalCobleEulerAllBranchPolynomial_derivative_eval_ne_zero K (b,i)
    exact hP.trans (by change x*y = 0; rw [he,mul_zero])
  have hA : IsUnit (a K b i) := isUnit_iff_ne_zero.mpr
    (EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) (b,i))
  have hh : h ≠ 0 := (unitA (RingHom.id K) hA).ne_zero
  have ht : x^t = x^(t-2*k)*x^(2*k) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  unfold originalCobleWeightedPairNumerator originalCobleWeightedPairDenominator
  rw [hP]
  change (x^(t-2*k)*h^varpi*y^t)/((x*y)^t*h^varpi) = (x^(2*k))⁻¹
  rw [mul_pow,ht]
  field_simp [hx,hy,hh]

theorem original_Coble_weighted_pair_frame_normalized_scalars_equal
    (i : ActualE0PairIndex) (t k varpi : ℕ) (hk : 2*k ≤ t) :
    originalCobleWeightedPairNumerator K i false t k varpi /
      originalCobleWeightedPairDenominator K i false t varpi =
    originalCobleWeightedPairNumerator K i true t k varpi /
      originalCobleWeightedPairDenominator K i true t varpi := by
  rw [original_Coble_weighted_pair_frame_scalar_normalization K i false t k varpi hk,
    original_Coble_weighted_pair_frame_scalar_normalization K i true t k varpi hk,
    original_Coble_pair_factor_derivative K i false,original_Coble_pair_factor_derivative K i true]
  change (((a K false i-a K true i)^(2*k))⁻¹) =
      (((a K true i-a K false i)^(2*k))⁻¹)
  rw [show a K false i-a K true i = -(a K true i-a K false i) by ring,
    pow_mul,pow_mul,neg_sq]

end EPIPaperISexticProj.E0AlgebraicSpecialization
