import EPIPaperIOriginalBinaryStructureHOneZero
import EPIPaperIOriginalBinaryTwistedDoubleCohomology
import EPIPaperIOriginalBinaryQuadraticObstructionHyperplane
import EPIPaperIOriginalBinaryQuadraticEulerSequence
import BiranIINativePolynomialProjectiveNegativeSections
import BiranIINativeHOneGlobalCokernel
import BiranIINativeTwoOpenSectionLift
import BiranIINativeIsoGroundGlobalSections
import Mathlib.Tactic.FinCases

/-! Paper I, Lemma 2.4: actual signed binary H¹(O(-2)) has dimension one over the original
ground field. Use the already proved literal quadratic Euler row of X₀²,X₁², twist it by two,
and apply the genuine derived cokernel comparison to the same native row. The middle is the
actual pair of structure sheaves, acyclic in H¹, and its H⁰ maps injectively since the true
H⁰(O(-2)) vanishes. This constructs a scalar codomain for the actual normal boundary without
asserting that any geometric class is nonzero. -/
namespace EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryTwistedDoubleCohomology
open EPIPaperI.OriginalBinaryStructureHOneZero
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (original_binary_global_twisting_finite_finrank)
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient)
open EPIPaperI.OriginalBinaryQuadraticEulerSequence
  (originalBinaryEulerLeft originalBinaryEulerRight original_binary_quadratic_euler_shortExact)
open BiranII.NativePolynomialProjectiveNegativeSections BiranII.NativeHOneGlobalCokernel
open BiranII.NativeTwoOpenSectionLift BiranII.NativeIsoGroundGlobalSections
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev M := T K (L K (-2) ⊞ L K (-2)) (L K 2)

private theorem original_binary_twisted_double_middle_dimensions :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Module.Finite K Γ(M K,⊤) ∧ Module.finrank K Γ(M K,⊤) = 2 ∧
      Subsingleton (Cohomology (M K) 1) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let e0 : Γ(O K,⊤) ≃ₗ[K] Γ(L K 0,⊤) :=
    nativeActualModuleIsoGroundSections K (Proj.unitIsoTwistingSheafZero (G K))
  obtain ⟨hFin0,hRank0⟩ := original_binary_global_twisting_finite_finrank K 0
  let _ : Module.Finite K Γ(L K 0,⊤) := hFin0
  let _ : Module.Finite K Γ(O K,⊤) := Module.Finite.equiv e0.symm
  have hRankO : Module.finrank K Γ(O K,⊤) = 1 := e0.finrank_eq.trans hRank0
  let eCO := cohomologyZeroBaseLinearEquiv K X (O K)
  let _ : Module.Finite K (Cohomology (O K) 0) := Module.Finite.equiv eCO.symm
  have hRankCO : Module.finrank K (Cohomology (O K) 0) = 1 := eCO.finrank_eq.trans hRankO
  let eM0 := originalBinaryTwistedDoubleCohomologyEquiv K 0
  let eM := cohomologyZeroBaseLinearEquiv K X (M K)
  let _ : Module.Finite K (Cohomology (M K) 0) := Module.Finite.equiv eM0.symm
  let _ : Module.Finite K Γ(M K,⊤) := Module.Finite.equiv eM
  have hRankPi : Module.finrank K (Fin 2 → Cohomology (O K) 0) = 2 := by
    simp [Module.finrank_pi_fintype, hRankCO]
  have hRankM : Module.finrank K Γ(M K,⊤) = 2 :=
    eM.finrank_eq.symm.trans (eM0.finrank_eq.trans hRankPi)
  let _ : Subsingleton (Cohomology (O K) 1) := original_binary_structure_HOne_zero K
  let eM1 := originalBinaryTwistedDoubleCohomologyEquiv K 1
  exact ⟨inferInstance,hRankM,⟨fun a b => eM1.injective (Subsingleton.elim _ _)⟩⟩

theorem original_binary_signed_minus_two_HOne_scalar :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Module.Finite K (Cohomology (L K (-2)) 1) ∧
      Module.finrank K (Cohomology (L K (-2)) 1) = 1 ∧
      Nonempty (Cohomology (L K (-2)) 1 ≃ₗ[K] K) := by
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
  obtain ⟨hz,hS⟩ := original_binary_twisted_normal_row_shortExact K i p hi hN
  let S := ShortComplex.mk (actualTwistedNormalLeft K i) (actualTwistedQuotient K p) hz
  have hS' : S.ShortExact := hS
  obtain ⟨hfM,hrM,hAc⟩ := original_binary_twisted_double_middle_dimensions K
  let _ : Module.Finite K Γ(S.X₂,⊤) := hfM
  obtain ⟨hfQ,hrQ⟩ := original_binary_global_twisting_finite_finrank K 2
  let _ : Module.Finite K Γ(S.X₃,⊤) := hfQ
  let _ : Mono S.f := hS'.mono_f
  have hex : Function.Exact (S.f.app ⊤) (S.g.app ⊤) :=
    native_sections_exact_of_mono_exact S hS'.exact ⊤
  let F := nativeActualGroundSectionsMap K S.g
  have hInj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr ?_
    intro x hx
    obtain ⟨z,hz'⟩ := (hex x).mp hx
    have hz0 : z = 0 :=
      actual_native_polynomial_projective_negative_sections (σ := Fin 2) K (-2) (by decide) z
    exact hz'.symm.trans ((congrArg (fun z : Γ(S.X₁,⊤) => S.f.app ⊤ z) hz0).trans
      ((S.f.app ⊤).hom.map_zero))
  have hrF : Module.finrank K F.range = 2 :=
    (LinearEquiv.ofInjective F hInj).finrank_eq.symm.trans hrM
  have hQuot : Module.finrank K (Γ(S.X₃,⊤) ⧸ F.range) +
      Module.finrank K F.range = Module.finrank K Γ(S.X₃,⊤) :=
    F.range.finrank_quotient_add_finrank
  have hQ : Module.finrank K Γ(S.X₃,⊤) = 3 := hrQ
  have hEq : Module.finrank K (Γ(S.X₃,⊤) ⧸ F.range) + 2 = 3 :=
    (congrArg (fun n : ℕ => Module.finrank K (Γ(S.X₃,⊤) ⧸ F.range) + n) hrF).symm.trans
      (hQuot.trans hQ)
  have hQdim : Module.finrank K (Γ(S.X₃,⊤) ⧸ F.range) = 1 := by omega
  let c := actualNativeHOneGlobalCokernelOfAcyclicMiddle K S hS' hAc
  let _ : Module.Finite K (Cohomology S.X₁ 1) := Module.Finite.equiv c
  have hCdim : Module.finrank K (Cohomology S.X₁ 1) = 1 := c.finrank_eq.symm.trans hQdim
  exact ⟨inferInstance,hCdim,⟨LinearEquiv.ofFinrankEq _ _ (hCdim.trans (Module.finrank_self K).symm)⟩⟩

end
end EPIPaperI.OriginalBinaryMinusTwoHOneScalar
