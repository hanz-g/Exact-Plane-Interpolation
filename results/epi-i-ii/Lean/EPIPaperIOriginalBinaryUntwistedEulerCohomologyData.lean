import EPIPaperIOriginalBinaryMinusTwoHOneScalar
import BiranIINativeCohomologyBiproductWarm
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.FinCases

/-! Exact finite native cohomology groups needed at the ends of the
untwisted quadratic Euler long exact sequence. On the actual binary
Proj, H⁰(O) has rank one; H⁰(O(-2)⊕O(-2)) is zero and H¹ of that same
literal native biproduct has rank two. No Euler-map or LES conversion
in this capsule. -/
namespace EPIPaperI.OriginalBinaryUntwistedEulerCohomologyData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (B)
open EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane (original_binary_global_twisting_finite_finrank)
open BiranII.NativePolynomialProjectiveNegativeSections BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeCohomologyBiproductWarm
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private def binaryBiprodToFin {C : Type*} [Category* C] [HasZeroMorphisms C]
    (M : C) [HasBinaryBiproduct M M] [HasBiproduct (fun _ : Fin 2 => M)] :
    M ⊞ M ≅ ⨁ (fun _ : Fin 2 => M) where
  hom := biproduct.lift fun j => if j = 0 then biprod.fst else biprod.snd
  inv := biprod.lift (biproduct.π (fun _ : Fin 2 => M) 0)
    (biproduct.π (fun _ : Fin 2 => M) 1)
  hom_inv_id := by
    apply biprod.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply biproduct.hom_ext
    intro j
    fin_cases j <;> simp [Category.assoc]

local instance originalBinaryMinusTwoFamilyBiproduct (K : Type u) [Field K] :
    HasBiproduct (fun _ : Fin 2 => L K (-2)) :=
  HasBiproduct.of_hasProduct _

private def eDouble (K : Type u) [Field K] (d : ℕ) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Cohomology (B K) d ≃ₗ[K] (Fin 2 → Cohomology (L K (-2)) d) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  exact (cohomologyBaseLinearEquivOfIso K (binaryBiprodToFin (L K (-2))) d).trans
    (nativeCohomologyBiproductWarmEquiv K (fun _ : Fin 2 => L K (-2)) d)

theorem original_binary_structure_HZero_finite_finrank
    (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Module.Finite K (Cohomology (O K) 0) ∧
      Module.finrank K (Cohomology (O K) 0) = 1 := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let eO : Γ(O K,⊤) ≃ₗ[K] Γ(L K 0,⊤) :=
    nativeActualModuleIsoGroundSections K (Proj.unitIsoTwistingSheafZero (G K))
  obtain ⟨hFin0,hRank0⟩ := original_binary_global_twisting_finite_finrank K 0
  let _ : Module.Finite K Γ(L K 0,⊤) := hFin0
  let _ : Module.Finite K Γ(O K,⊤) := Module.Finite.equiv eO.symm
  let cO := cohomologyZeroBaseLinearEquiv K X (O K)
  exact ⟨Module.Finite.equiv cO.symm,cO.finrank_eq.trans (eO.finrank_eq.trans hRank0)⟩

theorem original_binary_untwisted_euler_middle_cohomology
    (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Subsingleton (Cohomology (B K) 0) ∧ Module.Finite K (Cohomology (B K) 1) ∧
      Module.finrank K (Cohomology (B K) 1) = 2 := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let _ : Subsingleton (Γ(L K (-2),⊤)) := ⟨fun a b =>
    (actual_native_polynomial_projective_negative_sections (σ := Fin 2) K (-2) (by decide) a).trans
      (actual_native_polynomial_projective_negative_sections (σ := Fin 2) K (-2) (by decide) b).symm⟩
  let cA := cohomologyZeroBaseLinearEquiv K X (L K (-2))
  let _ : Subsingleton (Cohomology (L K (-2)) 0) := ⟨fun a b =>
    cA.injective (Subsingleton.elim _ _)⟩
  let eB₀ := eDouble K 0
  have hZero : Subsingleton (Cohomology (B K) 0) := ⟨fun a b =>
    eB₀.injective (Subsingleton.elim _ _)⟩
  obtain ⟨hA₁,hRankA₁,_⟩ := original_binary_signed_minus_two_HOne_scalar K
  let _ : Module.Finite K (Cohomology (L K (-2)) 1) := hA₁
  let eB₁ := eDouble K 1
  have hRankPi : Module.finrank K (Fin 2 → Cohomology (L K (-2)) 1) = 2 := by
    simp [Module.finrank_pi_fintype,hRankA₁]
  exact ⟨hZero,Module.Finite.equiv eB₁.symm,eB₁.finrank_eq.trans hRankPi⟩

end
end EPIPaperI.OriginalBinaryUntwistedEulerCohomologyData
