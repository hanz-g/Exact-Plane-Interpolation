import EPIPaperISexticOriginalNormalizationSimultaneousRationalApproximation
import EPIPaperISexticOriginalNormalizationPrincipalPartsGlobalLifting
import EPIPaperISexticOriginalNormalizationPrincipalPartsCohomology

/-! The actual original normalization principal-parts map is globally
surjective. The exact sequence then gives the original additive
cohomology comparison; no claim of K-linearity is needed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalNormalizationPrincipalPartsGamma_surjective :
    OriginalNormalizationPrincipalPartsGammaSurjective K := by
  intro s
  obtain ⟨r, hr⟩ := originalNormalizationPrincipalParts_simultaneousRationalApproximation K s
  obtain ⟨b, _, hb⟩ := originalNormalizationPrincipalParts_global_lift_of_fibre_approximation K s r hr
  exact ⟨b, hb⟩

theorem originalNormalizationPushforwardH1_subsingleton :
    Subsingleton (OriginalNormalizationPushforwardH1 K) :=
  originalNormalizationPushforwardH1_subsingleton_of_principalPartsGamma K
    (originalNormalizationPrincipalPartsGamma_surjective K)

def originalNormalizationActualAdditiveDefectToH1 :
    Γ(literalOriginalAbsNormalizationDefect K, ⊤) ≃+ OriginalNormalizationStructureH1 K :=
  originalNormalizationAdditiveDefectToH1_of_principalPartsGamma K
    (originalNormalizationPrincipalPartsGamma_surjective K)

end EPIPaperISexticProj
