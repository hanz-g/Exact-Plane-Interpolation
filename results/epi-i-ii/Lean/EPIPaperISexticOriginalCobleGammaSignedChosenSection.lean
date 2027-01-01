import EPIPaperISexticOriginalCobleGammaSignedInsertionAmbientInjective

/-! The exact original included product section, having the original
P20^m frame coefficient, maps to the signed generator under any exact
global same-inclusion comparison. No new chart copy or frame choice. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativeRegularProductPullback
open Proj.twistingSheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev I (m : ℕ) := (originalCobleGammaBinaryOldIdeal K)^m
private abbrev H := originalCobleGammaP20TargetTwist K
private abbrev L := originalCobleGammaP20SourceTwist K
private abbrev P (d m : ℕ) : (X K).Modules := product (I K m) (H K d)
private abbrev j (d m : ℕ) : P K d m ⟶ H K d := productι (I K m) (H K d)
private abbrev q (d m : ℕ) : L K d m ⟶ H K d := originalCobleGammaP20PowerInsertion K d m

theorem actual_original_Coble_Gamma_signed_comparison_of_chosen_section
    (d m : ℕ) (e : P K d m ≅ L K d m) (he : e.hom ≫ q K d m = j K d m)
    (U : (X K).affineOpens) (f : Poly K) (hf : f ∈ grade K 1)
    (hU : U.val ≤ Proj.basicOpen (grade K) f) (s : Γ(P K d m,U.val))
    (hs : (j K d m).app U.val s =
      (originalCobleGammaJDegreeOneCoeff K U.val f hf hU)^m •
        epiThinChartGenerator (originalCobleGammaP20OutDegree d) f hf U.val hU) :
    e.hom.app U.val s =
      epiThinChartGenerator (originalCobleGammaP20InDegree d m) f hf U.val hU := by
  have hj : (q K d m).app U.val (e.hom.app U.val s) = (j K d m).app U.val s :=
    congrArg (fun a : P K d m ⟶ H K d => a.app U.val s) he
  have hg := original_Coble_Gamma_P20_power_insertion_on_degree_one_chart K d m U.val f hf hU
  exact original_Coble_Gamma_signed_insertion_ambient_app_injective K d m U f hf hU
    (hj.trans (hs.trans hg.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
