import EPIPaperIOriginalBinaryEulerObstructionNonzero
import EPI.NormalTangent

/-! A thin exact native velocity witness, at the literal marked affine
sextic and actual binary O(-4). Given the actual surjective native
velocity map and its exact lifting-kernel characterization, every
basepoint-free ordered Euler pair has a non-lifting preimage of its
actual native nonzero unit obstruction. The large marked geometry
is consumed only by the subsequent original same-E specialization. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality (originalBinaryNormalObstructionClass)
open EPIPaperI.OriginalBinaryEulerObstructionNonzero
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem actual_native_bpf_euler_motion_witness
    (K : Type u) [Field K] (v : Ten → K × K) (F : R K)
    (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ homogeneousSubmodule (Fin 2) K 2)
    (h₁ : Q₁ ∈ homogeneousSubmodule (Fin 2) K 2)
    (hCover : Proj.basicOpen (homogeneousSubmodule (Fin 2) K) Q₀ ⊔
      Proj.basicOpen (homogeneousSubmodule (Fin 2) K) Q₁ = ⊤) :
    let G := homogeneousSubmodule (Fin 2) K
    let P := Proj G
    let O₄ := Proj.twistingSheaf G (-4)
    let _ : P.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) G⟩
    ∀ (T : Motion K →ₗ[K] Cohomology O₄ 1), Function.Surjective T →
      (∀ w : Motion K, T w = 0 ↔ sexticLift v F w) →
      let iE := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
      let pE := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
      ∃ (hiE : iE ≫ pE = 0) (hRow : (ShortComplex.mk iE pE hiE).ShortExact)
        (w : Motion K),
        T w = originalBinaryNormalObstructionClass K iE pE hiE hRow ∧
        originalBinaryNormalObstructionClass K iE pE hiE hRow ≠ 0 ∧
        ¬ sexticLift v F w := by
  intro G P O₄ overP T hSur hLift iE pE
  let _ : P.Over (Spec (CommRingCat.of K)) := overP
  obtain ⟨hiE,hRow,hEta⟩ := original_binary_quadratic_euler_obstruction_nonzero
    K Q₀ Q₁ h₀ h₁ hCover
  let η : Cohomology O₄ 1 := originalBinaryNormalObstructionClass K iE pE hiE hRow
  obtain ⟨w,hw⟩ := hSur η
  exact ⟨hiE,hRow,w,hw,hEta,fun h => hEta (hw.symm.trans ((hLift w).mpr h))⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
