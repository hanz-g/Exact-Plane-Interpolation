import EPIPaperISexticOriginalCoblePhysicalPairScalarCalibration
/-! The single structural ell_d from the whole original X0 plane
is allowed in both the W raw→canonical and old E_i target
comparisons. Absorb exactly the same ell_d into the raw coefficient
on both ordered branches before applying (13.4)/(13.5). -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (b : Bool) (i : ActualE0PairIndex) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i
private abbrev H (b : Bool) (i : ActualE0PairIndex) := paramPolynomial (RingHom.id K) (a K b i) (formA K)

theorem original_Coble_physical_common_scalar_pair_calibration
    (i : ActualE0PairIndex) (d q t k varpi : ℕ) (κ c elld : K) (raw : Bool → K)
    (hκ : κ ≠ 0) (hd : d=6*q+varpi) (hk : 2*k≤t)
    (hCal : ∀ b, c = elld * ((H K b i)^6)^q *
      ((((H K b i)^6)*(κ*(R K i).eval (a K b i)/(H K b i)^3)^2)⁻¹)^k * raw b) :
    originalCoblePhysicalNormalizedPairCoefficient K i false d t k varpi (elld*raw false) =
      originalCoblePhysicalNormalizedPairCoefficient K i true d t k varpi (elld*raw true) := by
  apply original_Coble_physical_pair_calibration_gives_equal_normalized_coefficients K i d q t k varpi κ c
      (fun b => elld*raw b) hκ hd hk
  intro b
  rw [hCal b]
  ring

theorem original_Coble_physical_common_scalar_cancel_pair
    (i : ActualE0PairIndex) (d t k varpi : ℕ) (elld : K) (raw : Bool → K)
    (hell : elld ≠ 0)
    (h : originalCoblePhysicalNormalizedPairCoefficient K i false d t k varpi (elld*raw false) =
      originalCoblePhysicalNormalizedPairCoefficient K i true d t k varpi (elld*raw true)) :
    originalCoblePhysicalNormalizedPairCoefficient K i false d t k varpi (raw false) =
      originalCoblePhysicalNormalizedPairCoefficient K i true d t k varpi (raw true) := by
  have hRead (b : Bool) :
      originalCoblePhysicalNormalizedPairCoefficient K i b d t k varpi (elld*raw b)=
        elld*originalCoblePhysicalNormalizedPairCoefficient K i b d t k varpi (raw b) := by
    unfold originalCoblePhysicalNormalizedPairCoefficient
    simp only [div_eq_mul_inv]
    ring
  apply mul_left_cancel₀ hell
  exact (hRead false).symm.trans (h.trans (hRead true))

end EPIPaperISexticProj.E0AlgebraicSpecialization
