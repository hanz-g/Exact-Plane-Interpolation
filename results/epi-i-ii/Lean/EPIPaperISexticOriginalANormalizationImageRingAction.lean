import EPIPaperISexticOriginalANormalizationDifferenceIso

/-! The original A-chart normalization difference is linear over its
original image ring, acting through the true common residue on each pair. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalAMarkedResidue (i : ActualE0PairIndex) : AffineImageRing K →+* K :=
  actualAffineImageParamRead K (EPI.Roster.embed K (EPI.Roster.model.left i))
    (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i)

def originalAMarkedResidues : AffineImageRing K →+* (ActualE0PairIndex → K) :=
  RingHom.pi (originalAMarkedResidue K)

namespace OriginalANormalizationActions

scoped instance originalAImageToNormalization : Algebra (AffineImageRing K) (SrcA K) :=
  (actualImageFactorRing K).toAlgebra

scoped instance originalAImageToMarkedProduct :
    Algebra (AffineImageRing K) (ActualE0PairIndex → K) :=
  (originalAMarkedResidues K).toAlgebra

end OriginalANormalizationActions

open scoped OriginalANormalizationActions

def originalANormalizationRangeR : Submodule (AffineImageRing K) (SrcA K) :=
  LinearMap.range (Algebra.linearMap (AffineImageRing K) (SrcA K))

abbrev OriginalANormalizationCokernelR :=
  SrcA K ⧸ originalANormalizationRangeR K

def originalATenOrderedDifferencesR :
    SrcA K →ₗ[AffineImageRing K] (ActualE0PairIndex → K) where
  toFun b := originalATenOrderedDifferences K b
  map_add' b c := map_add (originalATenOrderedDifferences K) b c
  map_smul' a b := by
    rw [RingHom.id_apply]
    have hB : a • b = actualImageFactorRing K a * b := Algebra.smul_def a b
    have hW : a • originalATenOrderedDifferences K b =
        originalAMarkedResidues K a * originalATenOrderedDifferences K b :=
      Algebra.smul_def a (originalATenOrderedDifferences K b)
    change originalATenOrderedDifferences K (a • b) = _
    rw [hB, hW]
    funext i
    exact originalATenOrderedDifferences_mul_image K a b i

/-- Viewed with the R-action, the kernel is still the same image of
the actual normalization pullback, not an ideal of the normalization ring. -/
theorem originalATenOrderedDifferencesR_ker :
    (originalATenOrderedDifferencesR K).ker = originalANormalizationRangeR K := by
  apply Submodule.ext
  intro b
  constructor
  · intro hb
    have hb' : originalATenOrderedDifferences K b = 0 := LinearMap.mem_ker.mp hb
    let e := originalANormalizationCokernelDifferencesEquiv K
    let q : OriginalANormalizationCokernel K := Submodule.Quotient.mk b
    have hz : e q = 0 := by
      funext i
      have hh : e q i = originalATenOrderedDifferences K b i :=
        (originalANormalizationCokernelDifferencesEquiv_mk K b i).trans
          (originalATenOrderedDifferences_apply K b i).symm
      exact hh.trans (congrFun hb' i)
    have hq : q = 0 := e.injective (hz.trans (map_zero e).symm)
    have hm : b ∈ LinearMap.range (originalANormalizationInclusion K).toLinearMap :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hm
    exact LinearMap.mem_range.mpr ⟨a, ha⟩
  · intro hb
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hb
    have hab : actualImageFactorRing K a = b := ha
    apply LinearMap.mem_ker.mpr
    change originalATenOrderedDifferences K b = 0
    exact Eq.mp (congrArg (fun c : SrcA K => originalATenOrderedDifferences K c = 0) hab)
      (originalATenOrderedDifferences_on_image K a)

private def originalANormalizationCokernelDifferencesR :
    OriginalANormalizationCokernelR K →ₗ[AffineImageRing K] (ActualE0PairIndex → K) :=
  (originalANormalizationRangeR K).liftQ (originalATenOrderedDifferencesR K)
    (originalATenOrderedDifferencesR_ker K).ge

private theorem originalANormalizationCokernelDifferencesR_injective :
    Function.Injective (originalANormalizationCokernelDifferencesR K) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨b, hb⟩ := (originalANormalizationRangeR K).mkQ_surjective q
  have hz : originalATenOrderedDifferencesR K b = 0 := by
    change originalANormalizationCokernelDifferencesR K
      ((originalANormalizationRangeR K).mkQ b) = 0
    rw [hb]
    exact hq
  have hm : b ∈ (originalATenOrderedDifferencesR K).ker := LinearMap.mem_ker.mpr hz
  rw [originalATenOrderedDifferencesR_ker K] at hm
  exact hb.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hm)

private theorem originalANormalizationCokernelDifferencesR_surjective :
    Function.Surjective (originalANormalizationCokernelDifferencesR K) := by
  intro w
  obtain ⟨b, hb⟩ := originalATenOrderedDifferences_surjective K w
  exact ⟨Submodule.Quotient.mk b, hb⟩

def originalANormalizationCokernelEquivR :
    OriginalANormalizationCokernelR K ≃ₗ[AffineImageRing K] (ActualE0PairIndex → K) :=
  LinearEquiv.ofBijective (originalANormalizationCokernelDifferencesR K)
    ⟨originalANormalizationCokernelDifferencesR_injective K,
      originalANormalizationCokernelDifferencesR_surjective K⟩

theorem originalANormalizationCokernelEquivR_mk (b : SrcA K) (i : ActualE0PairIndex) :
    originalANormalizationCokernelEquivR K (Submodule.Quotient.mk b) i =
      originalOrderedABranchRead K (false, i) b - originalOrderedABranchRead K (true, i) b :=
  originalATenOrderedDifferences_apply K b i

end EPIPaperISexticProj
