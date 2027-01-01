import EPIPaperIOriginalBinaryQuadraticEulerSequence
import EPIPaperIOriginalBinaryTwistNonzeroEndIso
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! Paper I, Lemma 2.4: identify the normal extension directly from its actual proper lifted
quadratic pencil. If the two base-point-free forms lift to the given actual normal middle
module, and at least one quadratic fails to lift, the induced morphism from the actual Euler row
is an isomorphism. The actual Ext-class compatibility is a conclusion, not a premise. -/
noncomputable section
namespace EPIPaperI.OriginalBinaryLiftedPencilNormalClass
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open EPIPaperI.OriginalBinaryQuadraticEulerSequence
open EPIPaperI.OriginalBinaryTwistNonzeroEndIso (original_binary_twist_endomorphism_isIso_of_ne_zero)
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

theorem original_binary_normal_class_of_proper_lifted_bpf_pencil
    (K : Type u) [Field K] (N : (J K).Modules)
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (Q₀ Q₁ : P K) (h₀ : Q₀ ∈ EPIPaperISexticProj.grade K 2)
    (h₁ : Q₁ ∈ EPIPaperISexticProj.grade K 2)
    (hCover : Proj.basicOpen (EPIPaperISexticProj.grade K) Q₀ ⊔
        Proj.basicOpen (EPIPaperISexticProj.grade K) Q₁ = ⊤)
    (t₀ t₁ : L K (-2) ⟶ N)
    (ht₀ : t₀ ≫ p = shift2 K Q₀ h₀) (ht₁ : t₁ ≫ p = shift2 K Q₁ h₁)
    (hProper : ∃ (Q : P K) (hQ : Q ∈ EPIPaperISexticProj.grade K 2),
      ¬ ∃ t : L K (-2) ⟶ N, t ≫ p = shift2 K Q hQ) :
    ∃ (hz : originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁ ≫
          originalBinaryEulerRight K Q₀ Q₁ h₀ h₁ = 0)
      (hEuler : (ShortComplex.mk (originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁)
        (originalBinaryEulerRight K Q₀ Q₁ h₀ h₁) hz).ShortExact)
      (a : L K (-4) ≅ L K (-4)) (e : B K ≅ N),
      e.hom = biprod.desc t₀ t₁ ∧
      originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁ ≫ e.hom = a.hom ≫ i ∧
      e.hom ≫ p = originalBinaryEulerRight K Q₀ Q₁ h₀ h₁ ∧
      hEuler.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) = hN.extClass := by
  let j := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
  let q := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
  obtain ⟨hz,hE⟩ := original_binary_quadratic_euler_shortExact K Q₀ Q₁ h₀ h₁ hCover
  let F : B K ⟶ N := biprod.desc t₀ t₁
  have hF : F ≫ p = q := by
    apply biprod.hom_ext'
    · change biprod.inl ≫ biprod.desc t₀ t₁ ≫ p =
        biprod.inl ≫ biprod.desc (shift2 K Q₀ h₀) (shift2 K Q₁ h₁)
      exact (biprod.inl_desc_assoc t₀ t₁ p).trans
        (ht₀.trans (biprod.inl_desc _ _).symm)
    · change biprod.inr ≫ biprod.desc t₀ t₁ ≫ p =
        biprod.inr ≫ biprod.desc (shift2 K Q₀ h₀) (shift2 K Q₁ h₁)
      exact (biprod.inr_desc_assoc t₀ t₁ p).trans
        (ht₁.trans (biprod.inr_desc _ _).symm)
  have hJF : (j ≫ F) ≫ p = 0 := by rw [Category.assoc,hF,hz]
  let _ : Mono i := hN.mono_f
  obtain ⟨a,ha⟩ := hN.exact.lift' (j ≫ F) hJF
  have hA : a ≠ 0 := by
    intro hA0
    have hJ0 : j ≫ F = 0 := ha.symm.trans (by rw [hA0,zero_comp])
    let _ : Epi q := hE.epi_g
    obtain ⟨s,hs⟩ := hE.exact.desc' F hJ0
    have hSec : s ≫ p = 𝟙 (O K) := by
      apply (cancel_epi q).1
      rw [← Category.assoc,hs,hF,Category.comp_id]
    obtain ⟨Q,hQ,hNo⟩ := hProper
    apply hNo
    exact ⟨shift2 K Q hQ ≫ s,by rw [Category.assoc,hSec,Category.comp_id]⟩
  let _ : IsIso a := original_binary_twist_endomorphism_isIso_of_ne_zero K (-4) a hA
  let S := ShortComplex.mk j q hz
  let T := ShortComplex.mk i p hi
  let φ : S ⟶ T :=
    { τ₁ := a
      τ₂ := F
      τ₃ := 𝟙 (O K)
      comm₁₂ := ha
      comm₂₃ := hF.trans (Category.comp_id q).symm }
  have hφ₁ : IsIso φ.τ₁ := inferInstanceAs (IsIso a)
  have hφ₃ : IsIso φ.τ₃ := inferInstanceAs (IsIso (𝟙 (O K)))
  let _ : IsIso F := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ hE hN hφ₁ hφ₃
  have hClass := ShortComplex.ShortExact.extClass_naturality hE hN φ
  change hE.extClass.comp (Ext.mk₀ a) (add_zero 1) =
    (Ext.mk₀ (𝟙 (O K))).comp hN.extClass (zero_add 1) at hClass
  rw [Ext.mk₀_id_comp] at hClass
  exact ⟨hz,hE,asIso a,asIso F,rfl,ha.symm,hF,hClass⟩

end EPIPaperI.OriginalBinaryLiftedPencilNormalClass
