import EPIPaperISexticOriginalCobleOriginalGammaAExceptionalIdeal
import EPIPaperISexticOriginalCobleOriginalConductorTwentyBranchPolynomial
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The exact image ideal of the original exceptional curve arrangement
on Γ is generated on its actual A chart by the degree-20 named divisor.
Off its support the same ideal image is the unit ideal. This is not
a substitution for the conormal module of Γ itself. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleOldExceptionalOnActualGamma :=
  (originalCobleOldExceptionalIdeal K).comap (originalCobleActualStrictTransformInclusion K)

abbrev originalCobleOldGammaTwentyFactorASection : Γ(Spec (CommRingCat.of (SrcA K)), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv
    (actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K))

theorem originalCobleOldGamma_A_exceptional_eq_twenty_factor :
    (originalCobleOldExceptionalOnActualGamma K).comap (originalCobleGammaConormalAChart K) =
      ofIdealTop (Ideal.span (Set.singleton (originalCobleOldGammaTwentyFactorASection K))) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv.hom
  let p := actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)
  have h := originalCobleOldJ_on_original_normalized_A K
  have hh := originalCobleNormalizedCenterA_eq_branch_polynomial K
  have hSet : e '' Set.singleton p = Set.singleton (e p) := Set.image_singleton
  have he : (Ideal.span (Set.singleton p)).map e = Ideal.span (Set.singleton (e p)) :=
    (Ideal.map_span e (Set.singleton p)).trans (congrArg Ideal.span hSet)
  exact h.trans (congrArg (fun D : Ideal (SrcA K) => ofIdealTop (D.map e)) hh |>.trans
    (congrArg ofIdealTop he))

abbrev originalCobleOldGammaOffTwentyDivisor :
    (OriginalCobleActualStrictTransform K).Opens :=
  (originalCobleOldExceptionalOnActualGamma K).support.compl

theorem originalCobleOldGamma_exceptional_off_twenty_divisor :
    (originalCobleOldExceptionalOnActualGamma K).comap
        (originalCobleOldGammaOffTwentyDivisor K).ι = ⊤ := by
  let D := originalCobleOldExceptionalOnActualGamma K
  let V := originalCobleOldGammaOffTwentyDivisor K
  apply (comap_eq_top_iff D V.ι).mpr
  exact top_unique (fun x _ => (Scheme.Hom.mem_preimage V.ι).mpr x.property)

end EPIPaperISexticProj.E0AlgebraicSpecialization
