import EPIPaperIOriginalBinaryTwistedNormalRow
import BiranIINativePushforwardGlobalSectionsCokernel
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Paper I, Lemma 2.4. The actual connecting homomorphism for the proved twisted normal short
exact row, over the original coefficient field. Its kernel is exactly the image of the actual
native global quotient map used in the pencil criterion. No choice of scalar functional and no
nonvanishing of the geometric obstruction. -/
namespace EPIPaperI.OriginalBinaryNormalBoundaryExact
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient)
open EPIPaperI.OriginalBinaryTwistedNormalRow
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def originalBinaryNormalBoundary
    {N : (J K).Modules} (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Γ(L K 2,⊤) →ₗ[K] Cohomology (L K (-2)) 1 := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let S := ShortComplex.mk (actualTwistedNormalLeft K i) (actualTwistedQuotient K p) hz
  have hS' : S.ShortExact := hS
  exact (cohomologyδBaseLinear K X hS' 0 1 rfl).comp
    (cohomologyZeroBaseLinearEquiv K X S.X₃).symm.toLinearMap

theorem original_binary_normal_boundary_exact
    {N : (J K).Modules} (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Function.Exact (nativeActualGroundSectionsMap K (actualTwistedQuotient K p))
      (originalBinaryNormalBoundary K i p hz hS) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let S := ShortComplex.mk (actualTwistedNormalLeft K i) (actualTwistedQuotient K p) hz
  have hS' : S.ShortExact := hS
  let eN := cohomologyZeroBaseLinearEquiv K X S.X₂
  let eQ := cohomologyZeroBaseLinearEquiv K X S.X₃
  let m := cohomologyMapBaseLinear K X S.g 0
  let δ := cohomologyδBaseLinear K X hS' 0 1 rfl
  let F := nativeActualGroundSectionsMap K S.g
  have hex : Function.Exact m δ :=
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X hS' 0
  have hsquare (z : Cohomology S.X₂ 0) : eQ (m z) = F (eN z) :=
    cohomologyZeroBaseLinearEquiv_naturality K X S.g z
  intro y
  change δ (eQ.symm y) = 0 ↔ ∃ x, F x = y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := (hex (eQ.symm y)).mp hy
    exact ⟨eN z,(hsquare z).symm.trans
      ((congrArg eQ hz).trans (eQ.apply_symm_apply y))⟩
  · rintro ⟨x,hx⟩
    have hEq : eQ (m (eN.symm x)) = y :=
      (hsquare (eN.symm x)).trans ((congrArg F (eN.apply_symm_apply x)).trans hx)
    have heq : m (eN.symm x) = eQ.symm y :=
      eQ.injective (hEq.trans (eQ.apply_symm_apply y).symm)
    exact (congrArg δ heq).symm.trans ((hex (m (eN.symm x))).mpr ⟨eN.symm x,rfl⟩)

theorem original_binary_normal_boundary_kernel
    {N : (J K).Modules} (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    LinearMap.range (nativeActualGroundSectionsMap K (actualTwistedQuotient K p)) =
      (originalBinaryNormalBoundary K i p hz hS).ker := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  exact (original_binary_normal_boundary_exact K i p hz hS).linearMap_ker_eq.symm

end
end EPIPaperI.OriginalBinaryNormalBoundaryExact
