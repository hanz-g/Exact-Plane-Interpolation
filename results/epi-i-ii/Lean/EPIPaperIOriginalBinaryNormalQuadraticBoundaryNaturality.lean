import EPIPaperIOriginalBinaryQuadraticTensorMapNaturality

/-! Paper I, Lemma 2.4. Under multiplication by the actual literal quadratic, the untwisted
normal obstruction class (the actual connecting map applied to the canonical unit section) maps
to the actual twisted boundary of that quadratic. This is the native cohomology naturality
square of the same two short exact rows, with both end identifications actual. It does not
assert the geometric obstruction is nonzero. -/
namespace EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection leftUnit)
open EPIPaperI.OriginalBinaryQuadraticTensorMapNaturality
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

def originalBinaryQuadraticObstructionMap (K : Type u) [Field K]
    (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2) :
    L K (-4) ⟶ L K (-2) :=
  originalBinaryQuadraticTensorMap K Q hQ (L K (-4)) ≫
    (originalBinaryMinusFourPlusTwoPair K).hom

def originalBinaryNormalObstructionClass
    (K : Type u) [Field K] {N : (J K).Modules}
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Cohomology (L K (-4)) 1 := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let S := ShortComplex.mk i p hi
  have hS : S.ShortExact := hN
  exact cohomologyδBaseLinear K X hS 0 1 rfl
    ((cohomologyZeroBaseLinearEquiv K X (O K)).symm ((O K).unitHomEquivTop (𝟙 (O K))))

theorem original_binary_normal_quadratic_boundary_naturality
    (K : Type u) [Field K] {N : (J K).Modules}
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
    (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
      (actualTwistedQuotient K p) hz).ShortExact)
    (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    cohomologyMapBaseLinear K X (originalBinaryQuadraticObstructionMap K Q hQ) 1
        (originalBinaryNormalObstructionClass K i p hi hN) =
      originalBinaryNormalBoundary K i p hz hS (qSection K Q hQ) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let S := ShortComplex.mk i p hi
  let T₀ := ShortComplex.mk (actualTwistedNormalLeft K i) (actualTwistedQuotient K p) hz
  have hS' : S.ShortExact := hN
  have hT' : T₀.ShortExact := hS
  let H := L K 2
  let a := originalBinaryMinusFourPlusTwoPair K
  let μ := originalBinaryQuadraticTensorMap K Q hQ
  let q : O K ⟶ H := H.unitHomEquivTop.symm (qSection K Q hQ)
  have hl : (μ (L K (-4)) ≫ a.hom) ≫ actualTwistedNormalLeft K i = i ≫ μ N := by
    change (μ (L K (-4)) ≫ a.hom) ≫ (a.inv ≫ namedTwistMap K i) = i ≫ μ N
    calc
      _ = μ (L K (-4)) ≫ namedTwistMap K i := by simp only [Category.assoc,Iso.hom_inv_id_assoc]
      _ = _ := original_binary_quadratic_tensor_map_natural K Q hQ i
  have hr : μ N ≫ actualTwistedQuotient K p = p ≫ q := by
    change μ N ≫ namedTwistMap K p ≫ (leftUnit K).hom = p ≫ q
    calc
      _ = (μ N ≫ namedTwistMap K p) ≫ (leftUnit K).hom := (Category.assoc _ _ _).symm
      _ = (p ≫ μ (O K)) ≫ (leftUnit K).hom :=
        congrArg (fun f : N ⟶ T K (O K) H => f ≫ (leftUnit K).hom)
          (original_binary_quadratic_tensor_map_natural K Q hQ p)
      _ = p ≫ (μ (O K) ≫ (leftUnit K).hom) := Category.assoc _ _ _
      _ = _ := congrArg (fun f : O K ⟶ H => p ≫ f)
        (original_binary_quadratic_tensor_map_unit K Q hQ)
  let φ : S ⟶ T₀ := { τ₁ := μ (L K (-4)) ≫ a.hom
                      τ₂ := μ N
                      τ₃ := q
                      comm₁₂ := hl
                      comm₂₃ := hr }
  let one := (O K).unitHomEquivTop (𝟙 (O K))
  let eO := cohomologyZeroBaseLinearEquiv K X S.X₃
  let eQ := cohomologyZeroBaseLinearEquiv K X T₀.X₃
  let z := eO.symm one
  let m := cohomologyMapBaseLinear K X φ.τ₃ 0
  let δ := cohomologyδBaseLinear K X hT' 0 1 rfl
  have hOneQ : q.app ⊤ one = qSection K Q hQ := by
    calc
      _ = H.unitHomEquivTop ((𝟙 (O K)) ≫ q) :=
        (Scheme.Modules.unitHomEquivTop_comp (O K) (𝟙 (O K)) q).symm
      _ = H.unitHomEquivTop q := congrArg H.unitHomEquivTop (Category.id_comp q)
      _ = _ := H.unitHomEquivTop.apply_symm_apply _
  have h₁ : eQ (m z) = qSection K Q hQ :=
    (cohomologyZeroBaseLinearEquiv_naturality K X φ.τ₃ z).trans
      ((congrArg (fun s : Γ(S.X₃,⊤) => q.app ⊤ s) (eO.apply_symm_apply one)).trans hOneQ)
  have h₂ : m z = eQ.symm (qSection K Q hQ) :=
    eQ.injective (h₁.trans (eQ.apply_symm_apply _).symm)
  have hNat := cohomologyδ_naturality hS' hT' φ 0 1 rfl z
  change cohomologyMapBaseLinear K X (originalBinaryQuadraticObstructionMap K Q hQ) 1
      (originalBinaryNormalObstructionClass K i p hi hN) = δ (m z) at hNat
  change cohomologyMapBaseLinear K X (originalBinaryQuadraticObstructionMap K Q hQ) 1
      (originalBinaryNormalObstructionClass K i p hi hN) = δ (eQ.symm (qSection K Q hQ))
  exact hNat.trans (congrArg δ h₂)

end
end EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality
