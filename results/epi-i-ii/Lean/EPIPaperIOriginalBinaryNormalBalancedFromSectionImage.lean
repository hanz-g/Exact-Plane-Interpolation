import BiranIINativePushforwardGlobalSectionsCokernel
import EPIPaperIOriginalBinarySectionPencilNormalClass
import EPIPaperIOriginalBinaryQuadraticObstructionHyperplane

/-! Paper I, Lemma 2.4, balance from the actual section image already identified with the given
rank-two bpf pencil. Two literal quadratic sections lift because they belong to the actual
quotient range. Not all literal quadratics lift, since canonical Hzero of the literal binary
Proj has rank three. Invoke the already held original native section-pencil normal-class
comparison, not a new geometric normal-class proof. -/
namespace EPIPaperI.OriginalBinaryNormalBalancedFromSectionImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryPolynomialTwisting (globalToTwistingSheaf_surjective)
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (original_binary_global_twisting_finite_finrank)
open EPIPaperI.OriginalBinarySectionPencilNormalClass
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_balanced_of_prescribed_section_image
    (K : Type u) [Field K] (N : (J K).Modules)
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    let F := nativeActualGroundSectionsMap K (actualTwistedQuotient K p)
    F.range = Submodule.span K (Set.range (fun j : Fin 2 =>
      if j = 0 then qSection K Q₀ h₀ else qSection K Q₁ h₁)) →
    Module.finrank K F.range = 2 →
      let j := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
      let q := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
      ∃ (hz : j ≫ q = 0) (hEuler : (ShortComplex.mk j q hz).ShortExact)
        (a : L K (-4) ≅ L K (-4)) (e : (L K (-2) ⊞ L K (-2)) ≅ N),
        j ≫ e.hom = a.hom ≫ i ∧ e.hom ≫ p = q ∧
          hEuler.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) = hN.extClass := by
  intro X overX F hPencil hRank
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  have hQ₀ : qSection K Q₀ h₀ ∈ F.range := by
    rw [hPencil]
    exact Submodule.subset_span ⟨(0 : Fin 2),by simp⟩
  have hQ₁ : qSection K Q₁ h₁ ∈ F.range := by
    rw [hPencil]
    exact Submodule.subset_span ⟨(1 : Fin 2),by simp⟩
  obtain ⟨s₀,hs₀⟩ := LinearMap.mem_range.mp hQ₀
  obtain ⟨s₁,hs₁⟩ := LinearMap.mem_range.mp hQ₁
  obtain ⟨_,hDim⟩ := original_binary_global_twisting_finite_finrank K 2
  have hNeTop : F.range ≠ ⊤ := by
    intro hTop
    have hThree : Module.finrank K F.range = 3 := by
      rw [hTop,finrank_top]
      exact hDim
    exact (by decide : (2 : ℕ) ≠ 3) (hRank.symm.trans hThree)
  have hProper : ∃ (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2),
      ¬ ∃ s : Γ(T K N (L K 2),⊤),
        (actualTwistedQuotient K p).app ⊤ s = qSection K Q hQ := by
    by_contra! hAll
    apply hNeTop
    apply LinearMap.range_eq_top.mpr
    intro s
    obtain ⟨Q,hQ⟩ := globalToTwistingSheaf_surjective K 2 s
    have hQ' : qSection K Q.1 Q.2 = s := hQ
    obtain ⟨t,ht⟩ := hAll Q.1 Q.2
    have ht' : F t = qSection K Q.1 Q.2 := ht
    exact ⟨t,ht'.trans hQ'⟩
  have hs₀' : (actualTwistedQuotient K p).app ⊤ s₀ = qSection K Q₀ h₀ := hs₀
  have hs₁' : (actualTwistedQuotient K p).app ⊤ s₁ = qSection K Q₁ h₁ := hs₁
  obtain ⟨hzE,hEuler,a,e,_,hLeft,hRight,hClass⟩ :=
    original_binary_normal_class_of_proper_section_pencil K N i p hi hN
      Q₀ Q₁ h₀ h₁ hCover s₀ s₁ hs₀' hs₁' hProper
  exact ⟨hzE,hEuler,a,e,hLeft,hRight,hClass⟩

end
end EPIPaperI.OriginalBinaryNormalBalancedFromSectionImage
