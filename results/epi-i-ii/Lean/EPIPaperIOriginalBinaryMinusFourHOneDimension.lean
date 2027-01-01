import EPIPaperIOriginalBinaryUntwistedEulerCohomologyData
import EPIPaperINativeHOneLeftExactDimension

/-! Paper I, Lemma 2.4, the exact original native signed normal-obstruction target. Separate
actual Euler cohomology group data from the actual native LES short-extension dimension lemma. -/
namespace EPIPaperI.OriginalBinaryMinusFourHOneDimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight original_binary_quadratic_euler_shortExact)
open EPIPaperI.OriginalBinaryStructureHOneZero
open EPIPaperI.OriginalBinaryUntwistedEulerCohomologyData
open EPIPaperI.NativeHOneLeftExactDimension
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_signed_minus_four_HOne_finrank (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Module.Finite K (Cohomology (L K (-4)) 1) ∧
      Module.finrank K (Cohomology (L K (-4)) 1) = 3 := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let Q₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0 ^ 2
  let Q₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1 ^ 2
  have h₀ : Q₀ ∈ G K 2 := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X_pow (R := K) (0 : Fin 2) 2)
  have h₁ : Q₁ ∈ G K 2 := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 2) 2)
  have hCov : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤ := by
    apply top_unique
    rw [← EPIPaperISexticProj.literalOriginalSource_standardCover K]
    apply iSup_le
    intro j
    fin_cases j
    · exact (Proj.basicOpen_pow (G K) (MvPolynomial.X (0 : Fin 2)) 2 (by decide)).symm.le.trans le_sup_left
    · exact (Proj.basicOpen_pow (G K) (MvPolynomial.X (1 : Fin 2)) 2 (by decide)).symm.le.trans le_sup_right
  let i := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
  let p := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
  obtain ⟨hi,hN⟩ := original_binary_quadratic_euler_shortExact K Q₀ Q₁ h₀ h₁ hCov
  let S := ShortComplex.mk i p hi
  have hS : S.ShortExact := hN
  obtain ⟨hFinO,hRankO⟩ := original_binary_structure_HZero_finite_finrank K
  obtain ⟨h₀B,hFinB,hRankB⟩ := original_binary_untwisted_euler_middle_cohomology K
  let _ : Module.Finite K (Cohomology S.X₃ 0) := hFinO
  let _ : Module.Finite K (Cohomology S.X₂ 1) := hFinB
  have h₁O : Subsingleton (Cohomology S.X₃ 1) := original_binary_structure_HOne_zero K
  obtain ⟨hFinite,hDim⟩ := actual_native_HOne_left_exact_dimension K S hS h₀B h₁O
  exact ⟨hFinite,hDim.trans (congrArg₂ (fun x y : ℕ => x+y) hRankO hRankB)⟩

end
end EPIPaperI.OriginalBinaryMinusFourHOneDimension
