import EPIPaperISexticOriginalCobleGammaJPowerAxisEquation
import EPIProjSignedHomogeneousShiftPower

/-! The same literal P20 power insertion between the signed original
binary twists, with exact actual chart scalar. Separate from the
regular product comparison and its cofinal sheaf descent. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjSignedHomogeneousShift
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev P := originalCobleGammaBranchPolynomialHomogeneous K
abbrev originalCobleGammaP20OutDegree (d : ℕ) : ℤ := ((6*d : ℕ) : ℤ)
abbrev originalCobleGammaP20InDegree (d m : ℕ) : ℤ := originalCobleGammaP20OutDegree d - ((20*m : ℕ) : ℤ)
abbrev originalCobleGammaP20TargetTwist (d : ℕ) := Proj.twistingSheaf (grade K) (originalCobleGammaP20OutDegree d)
abbrev originalCobleGammaP20SourceTwist (d m : ℕ) := Proj.twistingSheaf (grade K) (originalCobleGammaP20InDegree d m)

private theorem originalP20Power_grade (m : ℕ) : (P K)^m ∈ grade K (20*m) := by
  have h : (P K)^m ∈ grade K (m • (20 : ℕ)) :=
    SetLike.pow_mem_graded m (originalCobleGammaBranchPolynomialHomogeneous_grade K)
  exact ((Nat.nsmul_eq_mul m 20).trans (Nat.mul_comm m 20)) ▸ h

def originalCobleGammaP20PowerInsertion (d m : ℕ) : originalCobleGammaP20SourceTwist K d m ⟶ originalCobleGammaP20TargetTwist K d :=
  signedHomogeneousShiftTo (grade K) ((P K)^m) (originalP20Power_grade K m)
    (originalCobleGammaP20InDegree d m) (originalCobleGammaP20OutDegree d) (sub_add_cancel _ _)

theorem original_Coble_Gamma_P20_power_insertion_on_degree_one_chart (d m : ℕ) (V : (X K).Opens) (f : Poly K)
    (hf : f ∈ grade K 1) (hV : V ≤ Proj.basicOpen (grade K) f) :
    (originalCobleGammaP20PowerInsertion K d m).app V
      (epiThinChartGenerator (originalCobleGammaP20InDegree d m) f hf V hV) =
        (originalCobleGammaJDegreeOneCoeff K V f hf hV)^m •
          epiThinChartGenerator (originalCobleGammaP20OutDegree d) f hf V hV := by
  have h := signedHomogeneousShiftTo_on_chart_frame (grade K) ((P K)^m) (originalP20Power_grade K m)
    hf V hV (originalCobleGammaP20InDegree d m) (originalCobleGammaP20OutDegree d) (sub_add_cancel _ _)
  have hpow : signedHomogeneousChartCoeff (grade K) ((P K)^m) (originalP20Power_grade K m) hf V hV =
      (originalCobleGammaJDegreeOneCoeff K V f hf hV)^m :=
    signedHomogeneousChartCoeff_pow (grade K) (P K) (originalCobleGammaBranchPolynomialHomogeneous_grade K)
      hf V hV m (originalP20Power_grade K m)
  exact h.trans (congrArg (fun c : Γ(X K,V) => c • epiThinChartGenerator (originalCobleGammaP20OutDegree d) f hf V hV) hpow)

end EPIPaperISexticProj.E0AlgebraicSpecialization
