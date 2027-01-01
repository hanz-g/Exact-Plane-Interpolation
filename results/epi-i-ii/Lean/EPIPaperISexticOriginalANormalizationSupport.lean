import EPIPaperISexticOriginalANormalizationImageRingAction
import Mathlib.RingTheory.Support

/-! Ann and support of the actual normalization cokernel on A, with the
original ten maximal ideals. No assertion of branch completion or nodality. -/
noncomputable section

namespace EPIPaperISexticProj
open scoped OriginalANormalizationActions
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalAMarkedResidue_ker (i : ActualE0PairIndex) :
    RingHom.ker (originalAMarkedResidue K i) = (imagePoint K i).asIdeal :=
  (imagePoint_asIdeal K i).symm

theorem originalAMarkedPoint_isMaximal (i : ActualE0PairIndex) :
    (imagePoint K i).asIdeal.IsMaximal := by
  rw [← originalAMarkedResidue_ker K i]
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨algebraMap K (AffineImageRing K) c, actualAffineImageParamRead_scalar K _ _ c⟩

private theorem originalAMarkedResidues_ker :
    RingHom.ker (originalAMarkedResidues K) =
      Finset.univ.inf (fun i : ActualE0PairIndex => (imagePoint K i).asIdeal) := by
  ext a
  rw [RingHom.mem_ker, Submodule.mem_finsetInf]
  constructor
  · intro h i _
    have hh : originalAMarkedResidue K i a = 0 := congrFun h i
    have hm : a ∈ RingHom.ker (originalAMarkedResidue K i) := RingHom.mem_ker.mpr hh
    rw [originalAMarkedResidue_ker K i] at hm
    exact hm
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    rw [← originalAMarkedResidue_ker K i] at hi
    exact RingHom.mem_ker.mp hi

private theorem originalANormalizationAnn_eq_residueKernel :
    Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K) =
      RingHom.ker (originalAMarkedResidues K) := by
  let e := originalANormalizationCokernelEquivR K
  ext a
  rw [Module.mem_annihilator, RingHom.mem_ker]
  constructor
  · intro h
    have hz := congrArg e (h (e.symm (1 : ActualE0PairIndex → K)))
    have hs : a • (1 : ActualE0PairIndex → K) = 0 := by
      rw [map_smul, e.apply_symm_apply, map_zero] at hz
      exact hz
    exact (show originalAMarkedResidues K a = a • (1 : ActualE0PairIndex → K)
      from Algebra.algebraMap_eq_smul_one a).trans hs
  · intro h z
    apply e.injective
    rw [map_smul, map_zero]
    have he : a • e z = originalAMarkedResidues K a * e z := Algebra.smul_def a (e z)
    rw [he, h, zero_mul]

/-- The ideal of the ten true rational marks, without any additional factors. -/
theorem originalANormalizationAnn :
    Module.annihilator (AffineImageRing K) (OriginalANormalizationCokernelR K) =
      Finset.univ.inf (fun i : ActualE0PairIndex => (imagePoint K i).asIdeal) :=
  (originalANormalizationAnn_eq_residueKernel K).trans (originalAMarkedResidues_ker K)

/-- The canonical same-chart normalization quotient is supported precisely at
the ten true marked prime-spectrum points. Their distinctness is independent. -/
theorem originalANormalizationSupport :
    Module.support (AffineImageRing K) (OriginalANormalizationCokernelR K) =
      Set.range (imagePoint K) := by
  rw [(originalANormalizationCokernelEquivR K).support_eq, Module.support_of_algebra]
  change PrimeSpectrum.zeroLocus (↑(RingHom.ker (originalAMarkedResidues K)) : Set (AffineImageRing K)) = _
  rw [originalAMarkedResidues_ker K]
  ext p
  change Finset.univ.inf (fun i : ActualE0PairIndex => (imagePoint K i).asIdeal) ≤
      p.asIdeal ↔ p ∈ Set.range (imagePoint K)
  rw [p.isPrime.inf_le']
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, PrimeSpectrum.ext ((originalAMarkedPoint_isMaximal K i).eq_of_le
      p.isPrime.ne_top hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, le_rfl⟩

end EPIPaperISexticProj
