import EPIPaperISexticOriginalANormalizationGradedLayers
import EPIPaperISexticOriginalANormalizationQuotientDifferences
import EPIPaperISexticOriginalVeroneseGradedKernel

/-! Comparison of the original finite Veronese quotients with the actual
normalization cokernel on A, through the actual same fractions. No dimension
bound, support statement, or injectivity of the differences is asserted here. -/
noncomputable section
open HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
variable (K : Type u) [Field K]

abbrev OriginalAVeroneseNumerator (n : ℕ) := ↥(grade K (6*n))

private theorem originalAVeroneseDegreeEq (n : ℕ) : 6*n = n • (6 : ℕ) := by
  rw [Nat.nsmul_eq_mul, Nat.mul_comm]

private def originalAVeroneseReindex (n : ℕ) :
    OriginalAVeroneseNumerator K n →ₗ[K] LiteralOriginalAChartNumerator K n where
  toFun p := ⟨p.1, originalAVeroneseDegreeEq n ▸ p.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def originalAVeroneseFraction (n : ℕ) : OriginalAVeroneseNumerator K n →ₗ[K] SrcA K :=
  (literalOriginalAChartNumeratorMap K n).comp (originalAVeroneseReindex K n)

private theorem originalAVeroneseFraction_substitution (n : ℕ) (p : ↥(planeGrade K n)) :
    ∃ a : AffineImageRing K, actualImageFactorRing K a =
      originalAVeroneseFraction K n (literalSexticSubstitutionOnGrade K n p) := by
  have hn : n • (1 : ℕ) = n := (Nat.nsmul_eq_mul n 1).trans (Nat.mul_one n)
  let hp : p.1 ∈ planeGrade K (n • (1 : ℕ)) := hn.symm ▸ p.2
  let q : LiteralOriginalAChartNumerator K n :=
    literalOriginalAChartSubstitutionNumerator K n p.1 hp
  let x := Away.mk (planeGrade K) (planeY_grade K 0) n p.1 hp
  have he : originalAVeroneseReindex K n (literalSexticSubstitutionOnGrade K n p) = q :=
    Subtype.ext (literalSexticSubstitutionOnGrade_value K n p)
  have hfrac : originalAVeroneseFraction K n (literalSexticSubstitutionOnGrade K n p) =
      chartPullback K x := by
    change literalOriginalAChartNumeratorMap K n
      (originalAVeroneseReindex K n (literalSexticSubstitutionOnGrade K n p)) = _
    rw [he]
    exact literalOriginalAChartSubstitutionFraction K n p.1 hp
  obtain ⟨g, hg⟩ := planeWrite_surjective K x
  refine ⟨Ideal.Quotient.mk (affineImageIdeal K) g, ?_⟩
  have hf : actualImageFactorRing K (Ideal.Quotient.mk (affineImageIdeal K) g) =
      chartPullback K (planeWrite K g) :=
    RingHom.congr_fun (actualImageFactorRing_comp K) g
  exact hf.trans ((congrArg (chartPullback K) hg).trans hfrac.symm)

abbrev OriginalAVeroneseQuotient (n : ℕ) :=
  OriginalAVeroneseNumerator K n ⧸ (literalSexticSubstitutionOnGrade K n).range

private abbrev originalANormalizationMk :
    SrcA K →ₗ[K] OriginalANormalizationCokernel K :=
  (LinearMap.range (originalANormalizationInclusion K).toLinearMap).mkQ

private theorem originalAVeroneseRange_le_ker (n : ℕ) :
    (literalSexticSubstitutionOnGrade K n).range ≤
      LinearMap.ker ((originalANormalizationMk K).comp (originalAVeroneseFraction K n)) := by
  intro z hz
  obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hz
  obtain ⟨a, ha⟩ := originalAVeroneseFraction_substitution K n p
  apply LinearMap.mem_ker.mpr
  change Submodule.Quotient.mk
    (originalAVeroneseFraction K n (literalSexticSubstitutionOnGrade K n p)) =
      (0 : OriginalANormalizationCokernel K)
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range.mpr
    ⟨a, ha⟩)

def originalAVeroneseQuotientToNormalization (n : ℕ) :
    OriginalAVeroneseQuotient K n →ₗ[K] OriginalANormalizationCokernel K :=
  (literalSexticSubstitutionOnGrade K n).range.liftQ
    ((originalANormalizationMk K).comp (originalAVeroneseFraction K n))
    (originalAVeroneseRange_le_ker K n)

theorem originalAVeroneseQuotientToNormalization_mk
    (n : ℕ) (p : OriginalAVeroneseNumerator K n) :
    originalAVeroneseQuotientToNormalization K n (Submodule.Quotient.mk p) =
      originalANormalizationMk K (originalAVeroneseFraction K n p) := rfl

/-- Any finite list of true source-chart elements lifts, after passing to the
cokernel, to a single actual Veronese quotient of index n+6. -/
theorem originalANormalizationCokernel_common_layer
    {ι : Type v} [Fintype ι] (z : ι → SrcA K) :
    ∃ n : ℕ, ∃ p : ι → OriginalAVeroneseQuotient K (n+6),
      ∀ i, originalAVeroneseQuotientToNormalization K (n+6) (p i) =
        originalANormalizationMk K (z i) := by
  obtain ⟨N, hN, q, hq⟩ := literalOriginalAChartNumerator_common_level K z 6
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let p (i : ι) : OriginalAVeroneseNumerator K (n+6) :=
    ⟨(q i).1, (originalAVeroneseDegreeEq (n+6)).symm ▸ (q i).2⟩
  refine ⟨n, fun i => Submodule.Quotient.mk (p i), ?_⟩
  intro i
  rw [originalAVeroneseQuotientToNormalization_mk]
  apply congrArg (originalANormalizationMk K)
  have hqi : originalAVeroneseReindex K (n+6) (p i) = q i := Subtype.ext rfl
  change literalOriginalAChartNumeratorMap K (n+6)
    (originalAVeroneseReindex K (n+6) (p i)) = z i
  rw [hqi]
  exact hq i

end EPIPaperISexticProj
