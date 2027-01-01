import EPIFiniteLayerBasisInjectivity
import EPIPaperISexticOriginalANormalizationLayerCokernel
import EPIPaperISexticOriginalVeroneseGradedCodimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! Original §13.6 A-chart: the ordered residue difference is an isomorphism from the actual
normalization cokernel as a K-vector space. This is not the support or regularity theorem and
makes no completed-local claim. -/
noncomputable section
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- Injectivity is proved on one honest layer for each test vector, not by
assuming beforehand that the whole normalization cokernel is finite. -/
theorem originalANormalizationCokernelDifferences_injective :
    Function.Injective (originalANormalizationCokernelDifferences K) := by
  classical
  let L (n : ℕ) := OriginalAVeroneseQuotient K (n+6)
  let ρ (n : ℕ) : L n →ₗ[K] OriginalANormalizationCokernel K :=
    originalAVeroneseQuotientToNormalization K (n+6)
  let d := originalANormalizationCokernelDifferences K
  let W := ActualE0PairIndex → K
  let b : Module.Basis ActualE0PairIndex K W := Pi.basisFun K ActualE0PairIndex
  let _ : Module.Finite K W := Module.Finite.of_basis b
  have hfin (n : ℕ) : Module.Finite K (L n) := by
    let _ : Module.Finite K (OriginalAVeroneseNumerator K (n+6)) :=
      Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K (6*(n+6)))
    change Module.Finite K (OriginalAVeroneseNumerator K (n+6) ⧸
      (literalSexticSubstitutionOnGrade K (n+6)).range)
    infer_instance
  have hcard : Fintype.card ActualE0PairIndex = 10 := by
    change Fintype.card (Fin 2 × Fin 5) = 10
    simp [Fintype.card_prod]
  have hW : Module.finrank K W = 10 := (Module.finrank_eq_card_basis b).trans hcard
  have hdim (n : ℕ) : Module.finrank K (L n) = Module.finrank K W :=
    (literalSexticSubstitutionOnGrade_codimension_ten K n).trans hW.symm
  refine EPI.finiteLayerBasis_injective L ρ d b hfin hdim ?_
  intro x
  let N : Submodule K (SrcA K) :=
    LinearMap.range (originalANormalizationInclusion K).toLinearMap
  let preimage (i : ActualE0PairIndex) : OriginalANormalizationCokernel K :=
    Classical.choose (originalANormalizationCokernelDifferences_surjective K (b i))
  have hp (i : ActualE0PairIndex) : d (preimage i) = b i :=
    Classical.choose_spec (originalANormalizationCokernelDifferences_surjective K (b i))
  let z : Option ActualE0PairIndex → OriginalANormalizationCokernel K
    | none => x
    | some i => preimage i
  have hrep (j : Option ActualE0PairIndex) : ∃ r : SrcA K, N.mkQ r = z j :=
    N.mkQ_surjective (z j)
  choose r hr using hrep
  obtain ⟨n, l, hl⟩ := originalANormalizationCokernel_common_layer K r
  have hread (j : Option ActualE0PairIndex) : ρ n (l j) = z j := by
    have hh : ρ n (l j) = N.mkQ (r j) := hl j
    exact hh.trans (hr j)
  refine ⟨n, l none, fun i => l (some i), hread none, ?_⟩
  intro i
  exact (congrArg d (hread (some i))).trans (hp i)

def originalANormalizationCokernelDifferencesEquiv :
    OriginalANormalizationCokernel K ≃ₗ[K] (ActualE0PairIndex → K) :=
  LinearEquiv.ofBijective (originalANormalizationCokernelDifferences K)
    ⟨originalANormalizationCokernelDifferences_injective K,
      originalANormalizationCokernelDifferences_surjective K⟩

theorem originalANormalizationCokernelDifferencesEquiv_mk
    (b : SrcA K) (i : ActualE0PairIndex) :
    originalANormalizationCokernelDifferencesEquiv K (Submodule.Quotient.mk b) i =
      originalOrderedABranchRead K (false, i) b -
        originalOrderedABranchRead K (true, i) b :=
  originalANormalizationCokernelDifferences_mk K b i

end EPIPaperISexticProj
