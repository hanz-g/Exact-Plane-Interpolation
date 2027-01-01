import EPIPaperIOriginalBinaryEulerTwistedBoundary
import EPIPaperIOriginalBinaryNormalScalarBoundaryHyperplane
import Mathlib.Tactic.FinCases

/-! Paper I, Lemma 2.4: after twisting by two, the actual explicit ordered Euler quotient has
image exactly the prescribed rank-two quadratic pencil. The ordered independent homogeneous
quadratics are the given basis of the pencil, not an extra geometric constraint. Its actual
boundary is surjective and nonzero, and the two literal quadratics are recovered by the native
maps of the ordered summand inclusions. No assertion that a geometric normal bundle is this
explicit Euler model. -/
namespace EPIPaperI.OriginalBinaryEulerTwistedPencilImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (B originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback
open EPIPaperI.OriginalBinaryNormalBoundaryExact
open EPIPaperI.OriginalBinaryNormalScalarBoundaryHyperplane
open EPIPaperI.OriginalBinaryEulerTwistedBoundary
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (actualOriginalBinaryHomogeneousGroundSections actualOriginalBinaryHomogeneousGroundSections_apply
    original_binary_global_twisting_finite_finrank)
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_euler_twisted_quotient_exact_pencil
    (K : Type u) [Field K] (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (hBasis : LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then (⟨Q₀,h₀⟩ : G K 2) else ⟨Q₁,h₁⟩)) :
    let i := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
    let p := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
    ∃ (hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0)
      (hS : (ShortComplex.mk (actualTwistedNormalLeft K i)
        (actualTwistedQuotient K p) hz).ShortExact),
      let X := J K
      let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
      let F := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
      let q := fun j : Fin 2 => if j = 0 then qSection K Q₀ h₀ else qSection K Q₁ h₁
      Function.Surjective (originalBinaryNormalBoundary K i p hz hS) ∧
        originalBinaryNormalBoundary K i p hz hS ≠ 0 ∧
        F.range = (originalBinaryNormalBoundary K i p hz hS).ker ∧
        F.range = Submodule.span K (Set.range q) ∧ Module.finrank K F.range = 2 ∧
        F (original_binary_hom_twisted_sections_equiv K (B K) biprod.inl) = qSection K Q₀ h₀ ∧
        F (original_binary_hom_twisted_sections_equiv K (B K) biprod.inr) = qSection K Q₁ h₁ := by
  intro i p
  obtain ⟨hz,hS,hResult⟩ :=
    original_binary_euler_twisted_boundary_surjective K Q₀ Q₁ h₀ h₁ hCover
  refine ⟨hz,hS,?_⟩
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  intro F q
  obtain ⟨hSur,hNon⟩ := hResult
  let E := original_binary_hom_twisted_sections_equiv K (B K)
  let E₀ := original_binary_hom_twisted_sections_equiv K (O K)
  let ψ := (leftUnit K).hom.app (⊤ : (J K).Opens)
  let t₀ : L K (-2) ⟶ B K := biprod.inl
  let t₁ : L K (-2) ⟶ B K := biprod.inr
  have readQ (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2)
      (t : L K (-2) ⟶ B K) (ht : t ≫ p = qMap K Q hQ) :
      F (E t) = qSection K Q hQ := by
    have hn : ψ (E₀ (t ≫ p)) = F (E t) :=
      congrArg (fun z : Γ(T K (O K) (L K 2),⊤) => ψ z)
        (original_binary_hom_twisted_sections_equiv_natural K t p)
    exact hn.symm.trans
      ((congrArg (fun f : L K (-2) ⟶ O K => ψ (E₀ f)) ht).trans
        (original_binary_quadratic_twisted_quotient_section K Q hQ))
  have ht₀ : t₀ ≫ p = qMap K Q₀ h₀ :=
    biprod.inl_desc (qMap K Q₀ h₀) (qMap K Q₁ h₁)
  have ht₁ : t₁ ≫ p = qMap K Q₁ h₁ :=
    biprod.inr_desc (qMap K Q₀ h₀) (qMap K Q₁ h₁)
  have hRead₀ := readQ Q₀ h₀ t₀ ht₀
  have hRead₁ := readQ Q₁ h₁ t₁ ht₁
  have hKer : F.range = (originalBinaryNormalBoundary K i p hz hS).ker :=
    original_binary_normal_boundary_kernel K i p hz hS
  obtain ⟨_,_,_,_,hRank,_⟩ :=
    original_binary_normal_nonzero_boundary_hyperplane K i p hz hS hNon
  have hSpanLe : Submodule.span K (Set.range q) ≤ F.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact ⟨E t₀,hRead₀⟩
    · exact ⟨E t₁,hRead₁⟩
  let b : Fin 2 → G K 2 := fun j => if j = 0 then ⟨Q₀,h₀⟩ else ⟨Q₁,h₁⟩
  let eG := actualOriginalBinaryHomogeneousGroundSections K 2
  have hq : q = eG.toLinearMap ∘ b := by
    funext j
    fin_cases j
    · exact (actualOriginalBinaryHomogeneousGroundSections_apply K (⟨Q₀,h₀⟩ : G K 2)).symm
    · exact (actualOriginalBinaryHomogeneousGroundSections_apply K (⟨Q₁,h₁⟩ : G K 2)).symm
  have hLinear : LinearIndependent K q := by
    rw [hq]
    exact hBasis.map' eG.toLinearMap (LinearMap.ker_eq_bot.mpr eG.injective)
  have hSpanRank : Module.finrank K (Submodule.span K (Set.range q)) = 2 :=
    (finrank_span_eq_card hLinear).trans (Fintype.card_fin 2)
  obtain ⟨hFinite,_⟩ := original_binary_global_twisting_finite_finrank K 2
  let _ : Module.Finite K Γ(L K 2,⊤) := hFinite
  have hEq : Submodule.span K (Set.range q) = F.range :=
    Submodule.eq_of_le_of_finrank_le hSpanLe (hRank.trans hSpanRank.symm).le
  exact ⟨hSur,hNon,hKer,hEq.symm,hRank,hRead₀,hRead₁⟩

end
end EPIPaperI.OriginalBinaryEulerTwistedPencilImage
