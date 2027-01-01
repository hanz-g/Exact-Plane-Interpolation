import EPIPaperIOriginalBinaryNormalBoundaryExact
import EPIPaperIOriginalBinaryMinusTwoHOneScalar

/-! Paper I, Lemma 2.4 (normal pencil). For the same actual native twisted normal short exact
row, the nonzero actual connecting homomorphism has a two-dimensional kernel on the
three-dimensional homogeneous quadratic sections. The scalar comparison is the actual derived
H¹(O(-2)) linear equivalence. This gives the exact native lift criterion, not a substitute for
geometric nonvanishing or realization of a chosen projective extension class. -/
namespace EPIPaperI.OriginalBinaryNormalScalarBoundaryHyperplane
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryMinusTwoHOneScalar
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (original_binary_quadratic_obstruction_hyperplane)
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_nonzero_boundary_hyperplane
    (K : Type u) [Field K] {N : (J K).Modules} (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    originalBinaryNormalBoundary K i p hz hS ≠ 0 →
      ∃ e : Cohomology (L K (-2)) 1 ≃ₗ[K] K,
        let δ := e.toLinearMap.comp (originalBinaryNormalBoundary K i p hz hS)
        let F := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
        δ ≠ 0 ∧ Function.Exact F δ ∧ F.range = δ.ker ∧
          Module.finrank K F.range = 2 ∧
          ∃ (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2),
            δ (qSection K Q hQ) ≠ 0 ∧
            ¬ ∃ s : Γ(T K N (L K 2),⊤), (actualTwistedQuotient K p).app ⊤ s = qSection K Q hQ := by
  intro X overX hNon
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let B := originalBinaryNormalBoundary K i p hz hS
  let F := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
  obtain ⟨_,_,⟨e⟩⟩ := original_binary_signed_minus_two_HOne_scalar K
  let δ : Γ(L K 2,⊤) →ₗ[K] K := e.toLinearMap.comp B
  have hBne : B ≠ 0 := hNon
  have hδne : δ ≠ 0 := by
    intro h
    apply hBne
    apply LinearMap.ext
    intro x
    apply e.injective
    have hx : δ x = 0 := congrArg (fun f : Γ(L K 2,⊤) →ₗ[K] K => f x) h
    exact hx.trans e.map_zero.symm
  have hex : Function.Exact F B := original_binary_normal_boundary_exact K i p hz hS
  have hExact : Function.Exact F δ := by
    intro y
    constructor
    · intro hy
      exact (hex y).mp (e.injective (hy.trans e.map_zero.symm))
    · intro hy
      exact (congrArg e ((hex y).mpr hy)).trans e.map_zero
  have hKer : F.range = δ.ker := hExact.linearMap_ker_eq.symm
  obtain ⟨_,hKerDim,Q,hQ,hQne⟩ :=
    original_binary_quadratic_obstruction_hyperplane K δ hδne
  have hRank : Module.finrank K F.range = 2 :=
    (congrArg (fun W : Submodule K Γ(L K 2,⊤) => Module.finrank K W) hKer).trans hKerDim
  refine ⟨e,hδne,hExact,hKer,hRank,Q,hQ,hQne,?_⟩
  rintro ⟨z,hz'⟩
  have hZero : δ (F z) = 0 := (hExact (F z)).mpr ⟨z,rfl⟩
  have hQeq : F z = qSection K Q hQ := hz'
  exact hQne ((congrArg δ hQeq).symm.trans hZero)

end
end EPIPaperI.OriginalBinaryNormalScalarBoundaryHyperplane
