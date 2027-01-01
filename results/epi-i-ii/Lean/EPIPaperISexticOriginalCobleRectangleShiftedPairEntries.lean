import EPIPaperISexticOriginalCobleRectangleLaurentShift
import EPIPaperISexticOriginalCobleOppositeManuscriptJ

/-! Paper I §13.6: the original actual paired J rows already carry the frame denominator
Phi_0(a)^varpi. On the same E0 normalization, the exact param_A formula is Phi_0(a)=a².
Absorbing that denominator gives the signed exponent j-varpi, not a changed marked point or a
recomputed finite rank. The theorem is on the literal ordinary rectangle matrix itself. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleRectangleShiftedWeight {h p : ℕ} (r : Grid h p) (w : ℕ) : ℤ :=
  (r.1.val:ℤ)+2*((r.2.val:ℤ)-(w:ℤ))

def originalCobleRectangleShiftedPairTerm {h p : ℕ}
    (i : ActualE0BranchIndex) (r : Grid h p) (w k : ℕ) (u₀ : ℤ) : K :=
  (originalCobleEulerAllBranchParameter K i)^(originalCobleRectangleShiftedWeight r w) *
    (originalCobleOppositeLeadingGraphC K i)^k /
      ((originalCobleEulerAllBranchPolynomial K).eval
        (-originalCobleEulerAllBranchParameter K i))^u₀

theorem original_Coble_rectangle_monomial_J_shifted_coefficient
    (h p w : ℕ) (u₀ : ℤ) (i : ActualE0BranchIndex) (r : Grid h p) (k : ℕ) :
    (originalCobleOppositeManuscriptJPolynomial K i
      (originalCobleRectangleMonomial K r.1.val r.2.val) h p w u₀).coeff k =
      (((1-Polynomial.X)^r.1.val*(1+Polynomial.X)^(h-r.1.val) : K[X]).coeff k) *
      originalCobleRectangleShiftedPairTerm K i r w k u₀ := by
  rw [original_Coble_rectangle_monomial_J_coefficient]
  let a := originalCobleEulerAllBranchParameter K i
  let m := (originalCobleEulerAllBranchPolynomial K).eval (-a)
  let c := originalCobleOppositeLeadingGraphC K i
  have ha : a≠0 := originalCobleOppositeBranchParameter_ne_zero K i
  have hm : m≠0 := original_Coble_P20_eval_opposite_ne_zero K i
  have hA2 : a^2≠0 := pow_ne_zero _ ha
  have hz : m^u₀≠0 := zpow_ne_zero _ hm
  have hM : m^u₀.toNat*m^(-u₀)=m^(-u₀).toNat := by
    calc
      _ = m^((u₀.toNat:ℤ)+(-u₀)) := by rw [zpow_add₀ hm,zpow_natCast]
      _ = _ := by rw [show (u₀.toNat:ℤ)+(-u₀)=(((-u₀).toNat:ℕ):ℤ) by omega,zpow_natCast]
  have hDen : m^(-u₀).toNat/(m^u₀.toNat*(a^2)^w)=(m^u₀*(a^2)^w)⁻¹ := by
    rw [←hM,zpow_neg]
    field_simp [hm,hA2,hz]
  have hPow : a^(originalCobleRectangleShiftedWeight r w) =
      a^(r.1.val+2*r.2.val)/a^(2*w) := by
    unfold originalCobleRectangleShiftedWeight
    rw [show (r.1.val:ℤ)+2*((r.2.val:ℤ)-(w:ℤ)) =
      ((r.1.val+2*r.2.val:ℕ):ℤ)-((2*w:ℕ):ℤ) by omega,
      zpow_sub₀ ha,zpow_natCast,zpow_natCast]
  have hF : a^(r.1.val+2*r.2.val)*c^k*(m^(-u₀).toNat/(m^u₀.toNat*(a^2)^w)) =
      a^(originalCobleRectangleShiftedWeight r w)*c^k/m^u₀ := by
    rw [hDen,hPow,pow_mul,mul_inv_rev]
    simp only [div_eq_mul_inv]
    ring
  change (((1-Polynomial.X)^r.1.val*(1+Polynomial.X)^(h-r.1.val) : K[X]).coeff k) *
      (a^(r.1.val+2*r.2.val)*c^k*
        (m^(-u₀).toNat/(m^u₀.toNat*(paramPolynomial (RingHom.id K) a (formA K))^w))) =
    _
  rw [param_A (RingHom.id K) a]
  exact congrArg
    (fun z : K => (((1-Polynomial.X)^r.1.val*(1+Polynomial.X)^(h-r.1.val) : K[X]).coeff k)*z)
    hF

theorem original_Coble_rectangle_matrix_shifted_pair_entry
    (h p t w : ℕ) (u₀ : ℤ) (r : Grid h p) (q : OriginalCobleManuscriptPairRowIndex h t) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inr q) r =
      (((1-Polynomial.X)^r.1.val*(1+Polynomial.X)^(h-r.1.val) : K[X]).coeff q.2.val) *
        (originalCobleRectangleShiftedPairTerm K (false,q.1) r w q.2.val u₀ -
          originalCobleRectangleShiftedPairTerm K (true,q.1) r w q.2.val u₀) := by
  rw [original_Coble_rectangle_matrix_pair_entry,
    original_Coble_rectangle_monomial_J_shifted_coefficient,
    original_Coble_rectangle_monomial_J_shifted_coefficient]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
