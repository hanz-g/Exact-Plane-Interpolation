import EPIPaperICobleWBranchSeries
import EPIPaperISexticOriginalCobleOppositeLeadingGraphScalars
import EPICobleBivariatePolynomialCoefficientTable

/-! The literal manuscript pair-row polynomial definitions, separated
from the signed leading-coefficient comparison proof. This enables
the finite matrix construction independently of the geometric
physical top-symbol proof or inverse readback. Definitions are
unchanged, with the same original labels, signed u, and coefficients. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev C₀ (i : ActualE0BranchIndex) := originalCobleOppositeLeadingGraphC K i
private abbrev H (i : ActualE0BranchIndex) := paramPolynomial (RingHom.id K) (a K i) (formA K)

def originalCobleOppositeBranchRowNumerator
    (i : ActualE0BranchIndex) (G : WChartRing K) (h p : ℕ) : K[X] :=
  ∑ j : Fin (h+1), Polynomial.C ((bivariateBaseCoefficient K G p j.val).eval ((a K i)^2)) *
    (1+Polynomial.C (C₀ K i)*Polynomial.X)^(h-j.val) *
      (Polynomial.C (a K i)*(1-Polynomial.C (C₀ K i)*Polynomial.X))^j.val

def originalCobleOppositeManuscriptJPolynomial
    (i : ActualE0BranchIndex) (G : WChartRing K) (h p varpi : ℕ) (u₀ : ℤ) : K[X] :=
  Polynomial.C (((P K).eval (-a K i))^(-u₀).toNat /
    (((P K).eval (-a K i))^u₀.toNat*(H K i)^varpi)) *
      originalCobleOppositeBranchRowNumerator K i G h p


end EPIPaperISexticProj.E0AlgebraicSpecialization
