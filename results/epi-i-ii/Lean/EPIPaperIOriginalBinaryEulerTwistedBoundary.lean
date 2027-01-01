import EPIPaperIOriginalBinaryNormalBoundaryExact
import EPIPaperIOriginalBinaryMinusTwoHOneScalar

/-! Paper I, Lemma 2.4. For the explicit quadratic Euler sequence, rather than a geometric
normal middle given in advance, the actual twisted connecting homomorphism is surjective and
nonzero: the middle is the actual pair of acyclic structure sheaves and H¹(O(-2)) is the proved
one-dimensional native space. No geometric disk, extension-direction realization or base
nonvanishing is assumed. -/
namespace EPIPaperI.OriginalBinaryEulerTwistedBoundary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open EPIPaperI.OriginalBinaryStructureHOneZero
open EPIPaperI.OriginalBinaryTwistedDoubleCohomology
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_euler_twisted_boundary_surjective
    (K : Type u) [Field K] (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤) :
    let i := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
    let p := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
    ∃ (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
      (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
        (actualTwistedQuotient K p) hz).ShortExact),
      let X := J K
      let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
      Function.Surjective (originalBinaryNormalBoundary K i p hz hS) ∧
        originalBinaryNormalBoundary K i p hz hS ≠ 0 := by
  intro i p
  obtain ⟨hi,hN⟩ := EPIPaperI.OriginalBinaryQuadraticEulerSequence.original_binary_quadratic_euler_shortExact K Q₀ Q₁ h₀ h₁ hCover
  obtain ⟨hz,hS⟩ := original_binary_twisted_normal_row_shortExact K i p hi hN
  refine ⟨hz,hS,?_⟩
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let S := ShortComplex.mk (actualTwistedNormalLeft K i) (actualTwistedQuotient K p) hz
  have hS' : S.ShortExact := hS
  let eM := originalBinaryTwistedDoubleCohomologyEquiv K 1
  let _ : Subsingleton (Cohomology (O K) 1) := original_binary_structure_HOne_zero K
  have hAc : Subsingleton (Cohomology S.X₂ 1) :=
    ⟨fun a b => eM.injective (Subsingleton.elim _ _)⟩
  let eQ := cohomologyZeroBaseLinearEquiv K X S.X₃
  let δ := cohomologyδBaseLinear K X hS' 0 1 rfl
  let B₀ := originalBinaryNormalBoundary K i p hz hS
  have hSur : Function.Surjective B₀ := by
    intro y
    obtain ⟨z,hzy⟩ := cohomologyδ_surjective hS' 0 1 rfl hAc y
    refine ⟨eQ z,?_⟩
    change δ (eQ.symm (eQ z)) = y
    exact (congrArg δ (eQ.symm_apply_apply z)).trans hzy
  obtain ⟨_,_,⟨e⟩⟩ := original_binary_signed_minus_two_HOne_scalar K
  refine ⟨hSur,?_⟩
  intro h
  obtain ⟨z,hzy⟩ := hSur (e.symm 1)
  have hz0 : B₀ z = 0 :=
    congrArg (fun f : Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 => f z) h
  exact one_ne_zero ((e.apply_symm_apply 1).symm.trans
    ((congrArg e hzy).symm.trans ((congrArg e hz0).trans e.map_zero)))

end
end EPIPaperI.OriginalBinaryEulerTwistedBoundary
