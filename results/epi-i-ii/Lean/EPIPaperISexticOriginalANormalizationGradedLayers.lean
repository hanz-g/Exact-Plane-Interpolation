import EPIPaperISexticOriginalY0SubstitutionKernel

/-! The actual normalization A chart is exhausted by the original
degree-6n slices divided by A^n. The original plane degree-n substitution
maps into exactly the original chart pullback in this normalization. -/
noncomputable section
open HomogeneousLocalization
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
variable (K : Type u) [Field K]

abbrev LiteralOriginalAChartNumerator (n : ℕ) := ↥(grade K (n • (6 : ℕ)))

def literalOriginalAChartNumeratorMap (n : ℕ) :
    LiteralOriginalAChartNumerator K n →ₗ[K] SrcA K :=
  Away.mkLinearMap (𝒜 := grade K) (formA_grade K) n

theorem literalOriginalAChartNumerator_common_level
    {ι : Type v} [Fintype ι] (z : ι → SrcA K) (lower : ℕ) :
    ∃ N ≥ lower, ∃ p : ι → LiteralOriginalAChartNumerator K N,
      ∀ i, literalOriginalAChartNumeratorMap K N (p i) = z i := by
  classical
  have hz (i : ι) : ∃ n, ∃ p : LiteralOriginalAChartNumerator K n,
      literalOriginalAChartNumeratorMap K n p = z i := by
    obtain ⟨n, p, hp, he⟩ := Away.mk_surjective (grade K) (formA_grade K) (z i)
    exact ⟨n, ⟨p, hp⟩, he⟩
  choose n p hp using hz
  let N := max lower (Finset.univ.sup n)
  have hle (i : ι) : n i ≤ N :=
    (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (le_max_right lower _)
  refine ⟨N, le_max_left _ _, fun i => Away.promoteNumerator (formA_grade K) (n i) N (hle i) (p i), ?_⟩
  intro i
  exact (Away.mkLinearMap_promoteNumerator (formA_grade K) (n i) N (hle i) (p i)).trans (hp i)

def literalOriginalAChartSubstitutionNumerator (n : ℕ) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ planeGrade K (n • (1 : ℕ))) : LiteralOriginalAChartNumerator K n where
  val := literalSexticSubstitution K p
  property := by
    have hn : n • (1 : ℕ) = n := by rw [Nat.nsmul_eq_mul, Nat.mul_one]
    have hn₆ : n • (6 : ℕ) = 6*n := by rw [Nat.nsmul_eq_mul, Nat.mul_comm]
    rw [hn₆]
    exact literalSexticSubstitution_homogeneous K n p (hn ▸ hp)

theorem literalOriginalAChartSubstitutionFraction (n : ℕ) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ planeGrade K (n • (1 : ℕ))) :
    literalOriginalAChartNumeratorMap K n (literalOriginalAChartSubstitutionNumerator K n p hp) =
      chartPullback K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) := by
  let S := OrdA K
  let c := algebraMap (Poly K) S
  let v := algebraMap (SrcA K) S
  let y := c (formA K)
  let q := literalOriginalAChartSubstitutionNumerator K n p hp
  let z := chartPullback K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp)
  let x := literalOriginalAChartNumeratorMap K n q
  have hz : v z * y^n = c q.1 := chartPullback_Y0_clear_numerator K n p hp
  let s : Submonoid.powers (formA K) := ⟨(formA K)^n, n, rfl⟩
  have hx : v x * y^n = c q.1 := by
    change (Away.mk (grade K) (formA_grade K) n q.1 q.2).val * y^n = c q.1
    rw [Away.val_mk, Localization.mk_eq_mk'_apply]
    have hh : IsLocalization.mk' S q.1 s * c (s : Poly K) = c q.1 :=
      IsLocalization.mk'_spec S q.1 s
    simpa only [s, y, map_pow] using hh
  have hu : IsUnit y := IsLocalization.map_units S
    (⟨formA K, 1, pow_one _⟩ : Submonoid.powers (formA K))
  apply (show Function.Injective v from val_injective _)
  exact (hu.pow n).mul_left_inj.mp (hx.trans hz.symm)

end EPIPaperISexticProj
