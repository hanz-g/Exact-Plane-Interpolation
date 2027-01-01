import EPIPaperISexticOriginalAOrderedDifferences
import EPIPaperISexticActualE0FiveLiftRosterImage
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Paper I §13.6. Descend the ten ordered differences to the actual
normalization cokernel on A. This is a quotient as a K-vector space;
the range of the normalization map is not being treated as an ideal. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

/-- The actual original affine normalization arrow with its actual K scalars. -/
def originalANormalizationInclusion : AffineImageRing K →ₐ[K] SrcA K where
  __ := actualImageFactorRing K
  commutes' c := by
    change actualImageFactorRing K
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.C c)) = algebraMap K (SrcA K) c
    exact (RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.C c)).trans
      ((affinePlaneMap K).commutes c)

abbrev OriginalANormalizationCokernel :=
  SrcA K ⧸ LinearMap.range (originalANormalizationInclusion K).toLinearMap

variable [CharZero K] [IsAlgClosed K]

/-- Equality of the actual two residue homomorphisms after restriction,
not merely an equality of the two prime ideals. -/
theorem originalANormalization_pairRead (i : ActualE0PairIndex) (a : AffineImageRing K) :
    originalOrderedABranchRead K (false, i) (actualImageFactorRing K a) =
      originalOrderedABranchRead K (true, i) (actualImageFactorRing K a) := by
  let u := EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  let v := EPI.Roster.model.right_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  change actualAffineImageParamRead K (EPI.Roster.embed K (EPI.Roster.model.left i)) u a =
    actualAffineImageParamRead K (EPI.Roster.embed K (EPI.Roster.model.right i)) v a
  exact RingHom.congr_fun
    (EPI.Roster.model.pair_affineImageRead_eq (EPI.Roster.embed K)
      (EPI.Roster.embed_injective K) i) a

theorem originalATenOrderedDifferences_on_image (a : AffineImageRing K) :
    originalATenOrderedDifferences K (actualImageFactorRing K a) = 0 := by
  funext i
  change originalATenOrderedDifferences K (actualImageFactorRing K a) i = (0 : K)
  rw [originalATenOrderedDifferences_apply, originalANormalization_pairRead K i, sub_self]

private theorem originalATenOrderedDifferences_range_le_ker :
    LinearMap.range (originalANormalizationInclusion K).toLinearMap ≤
      LinearMap.ker (originalATenOrderedDifferences K) := by
  intro b hb
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hb
  rw [LinearMap.mem_ker, ← ha]
  exact originalATenOrderedDifferences_on_image K a

/-- Pair differences descend to the genuine A-chart normalization cokernel. -/
def originalANormalizationCokernelDifferences :
    OriginalANormalizationCokernel K →ₗ[K] (ActualE0PairIndex → K) :=
  (LinearMap.range (originalANormalizationInclusion K).toLinearMap).liftQ
    (originalATenOrderedDifferences K) (originalATenOrderedDifferences_range_le_ker K)

theorem originalANormalizationCokernelDifferences_mk
    (b : SrcA K) (i : ActualE0PairIndex) :
    originalANormalizationCokernelDifferences K (Submodule.Quotient.mk b) i =
      originalOrderedABranchRead K (false, i) b - originalOrderedABranchRead K (true, i) b := by
  exact originalATenOrderedDifferences_apply K b i

theorem originalANormalizationCokernelDifferences_surjective :
    Function.Surjective (originalANormalizationCokernelDifferences K) := by
  intro w
  obtain ⟨b, hb⟩ := originalATenOrderedDifferences_surjective K w
  refine ⟨Submodule.Quotient.mk b, ?_⟩
  change originalATenOrderedDifferences K b = w
  exact hb

/-- On each coordinate an element of the affine image ring acts by its common value at the
ordered pair. -/
theorem originalATenOrderedDifferences_mul_image
    (a : AffineImageRing K) (b : SrcA K) (i : ActualE0PairIndex) :
    originalATenOrderedDifferences K (actualImageFactorRing K a * b) i =
      actualAffineImageParamRead K (EPI.Roster.embed K (EPI.Roster.model.left i))
        (EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i) a *
        originalATenOrderedDifferences K b i := by
  let l := originalOrderedABranchRead K (false, i)
  let r := originalOrderedABranchRead K (true, i)
  let c := actualImageFactorRing K a
  have h : l c = r c := originalANormalization_pairRead K i a
  rw [originalATenOrderedDifferences_apply, originalATenOrderedDifferences_apply]
  change l (c * b) - r (c * b) = l c * (l b - r b)
  simp only [map_mul]
  rw [← h, mul_sub]

end EPIPaperISexticProj
