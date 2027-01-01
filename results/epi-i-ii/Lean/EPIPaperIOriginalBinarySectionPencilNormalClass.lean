import EPIPaperIOriginalBinaryQuadraticTwistedReadback
import EPIPaperIOriginalBinaryLiftedPencilNormalClass

/-! Paper I, Lemma 2.4: the actual native H⁰(N(2)) image criterion, not assumed extension-class
equality. An ordered base-point-free quadratic pencil lifts as sections and at least one
quadratic does not lift. The actual normal middle module is the balanced Euler row, with the
exact ordered lifts as its map and the actual projective Ext-class equality as conclusion. -/
namespace EPIPaperI.OriginalBinarySectionPencilNormalClass
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryLiftedPencilNormalClass
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private theorem leftUnit_top_injective :
    Function.Injective ((leftUnit K).hom.app (⊤ : (J K).Opens)) := by
  let M := T K (O K) (L K 2)
  let e := leftUnit K
  have h (z : Γ(M,⊤)) : e.inv.app ⊤ (e.hom.app ⊤ z) = z := by
    have h₀ := congrArg (fun g : M ⟶ M => g.app ⊤ z) e.hom_inv_id
    change e.inv.app ⊤ (e.hom.app ⊤ z) = z at h₀
    exact h₀
  intro x y hxy
  exact (h x).symm.trans ((congrArg (fun z : Γ(L K 2,⊤) => e.inv.app ⊤ z) hxy).trans (h y))

theorem original_binary_quadratic_lift_as_section_iff
    {N : (J K).Modules} (p : N ⟶ O K) (Q : P K) (hQ : Q ∈ G K 2)
    (t : L K (-2) ⟶ N) :
    (actualTwistedQuotient K p).app ⊤ (original_binary_hom_twisted_sections_equiv K N t) =
      qSection K Q hQ ↔ t ≫ p = qMap K Q hQ := by
  let E := original_binary_hom_twisted_sections_equiv K (O K)
  let ψ := (leftUnit K).hom.app (⊤ : (J K).Opens)
  have hn : ψ (E (t ≫ p)) =
      (actualTwistedQuotient K p).app ⊤ (original_binary_hom_twisted_sections_equiv K N t) :=
    congrArg (fun z : Γ(T K (O K) (L K 2),⊤) => ψ z)
      (original_binary_hom_twisted_sections_equiv_natural K t p)
  have hq : ψ (E (qMap K Q hQ)) = qSection K Q hQ :=
    original_binary_quadratic_twisted_quotient_section K Q hQ
  constructor
  · intro h
    exact E.injective (leftUnit_top_injective K (hn.trans (h.trans hq.symm)))
  · intro h
    exact hn.symm.trans ((congrArg (fun f : L K (-2) ⟶ O K => ψ (E f)) h).trans hq)

abbrev B := L K (-2) ⊞ L K (-2)

theorem original_binary_normal_class_of_proper_section_pencil
    (N : (J K).Modules) (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (Q₀ Q₁ : P K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)
    (hCover : Proj.basicOpen (G K) Q₀ ⊔ Proj.basicOpen (G K) Q₁ = ⊤)
    (s₀ s₁ : Γ(T K N (L K 2),⊤))
    (hs₀ : (actualTwistedQuotient K p).app ⊤ s₀ = qSection K Q₀ h₀)
    (hs₁ : (actualTwistedQuotient K p).app ⊤ s₁ = qSection K Q₁ h₁)
    (hProper : ∃ (Q : P K) (hQ : Q ∈ G K 2),
      ¬ ∃ s : Γ(T K N (L K 2),⊤), (actualTwistedQuotient K p).app ⊤ s = qSection K Q hQ) :
    ∃ (hz : originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁ ≫
          originalBinaryEulerRight K Q₀ Q₁ h₀ h₁ = 0)
      (hEuler : (ShortComplex.mk (originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁)
        (originalBinaryEulerRight K Q₀ Q₁ h₀ h₁) hz).ShortExact)
      (a : L K (-4) ≅ L K (-4)) (e : B K ≅ N),
      e.hom = biprod.desc ((original_binary_hom_twisted_sections_equiv K N).symm s₀)
        ((original_binary_hom_twisted_sections_equiv K N).symm s₁) ∧
      originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁ ≫ e.hom = a.hom ≫ i ∧
      e.hom ≫ p = originalBinaryEulerRight K Q₀ Q₁ h₀ h₁ ∧
      hEuler.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) = hN.extClass := by
  let E := original_binary_hom_twisted_sections_equiv K N
  let t₀ := E.symm s₀
  let t₁ := E.symm s₁
  have h₀' : t₀ ≫ p = qMap K Q₀ h₀ :=
    (original_binary_quadratic_lift_as_section_iff K p Q₀ h₀ t₀).mp
      ((congrArg (fun s : Γ(T K N (L K 2),⊤) =>
        (actualTwistedQuotient K p).app ⊤ s) (E.apply_symm_apply s₀)).trans hs₀)
  have h₁' : t₁ ≫ p = qMap K Q₁ h₁ :=
    (original_binary_quadratic_lift_as_section_iff K p Q₁ h₁ t₁).mp
      ((congrArg (fun s : Γ(T K N (L K 2),⊤) =>
        (actualTwistedQuotient K p).app ⊤ s) (E.apply_symm_apply s₁)).trans hs₁)
  obtain ⟨Q,hQ,hNo⟩ := hProper
  have hp : ∃ (Q : P K) (hQ : Q ∈ G K 2),
      ¬ ∃ t : L K (-2) ⟶ N, t ≫ p = qMap K Q hQ := by
    refine ⟨Q,hQ,?_⟩
    rintro ⟨t,ht⟩
    exact hNo ⟨E t,(original_binary_quadratic_lift_as_section_iff K p Q hQ t).mpr ht⟩
  exact original_binary_normal_class_of_proper_lifted_bpf_pencil K N i p hi hN
    Q₀ Q₁ h₀ h₁ hCover t₀ t₁ h₀' h₁' hp

end
end EPIPaperI.OriginalBinarySectionPencilNormalClass
