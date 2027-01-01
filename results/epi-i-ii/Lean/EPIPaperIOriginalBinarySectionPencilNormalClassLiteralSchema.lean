import EPIPaperIOriginalBinaryQuadraticTwistedReadback
import EPIPaperIOriginalBinaryLiftedPencilNormalClass

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open EPI.ProjNegativeHomogeneousMultiplication
open EPIPaperI.OriginalBinaryHomTwistedSections (original_binary_hom_twisted_sections_equiv)
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

namespace EPIPaperI.OriginalBinarySectionPencilNormalClass
private abbrev JJ (K : Type u) [Field K] := Proj (EPIPaperISexticProj.grade K)
private abbrev LL (K : Type u) [Field K] (n : ℤ) : (JJ K).Modules :=
  Proj.twistingSheaf (EPIPaperISexticProj.grade K) n
private abbrev OO (K : Type u) [Field K] : (JJ K).Modules :=
  SheafOfModules.unit (JJ K).ringCatSheaf
private abbrev BB (K : Type u) [Field K] : (JJ K).Modules := LL K (-2) ⊞ LL K (-2)
private abbrev TT (K : Type u) [Field K] (N : (JJ K).Modules) : (JJ K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (JJ K).sheaf N (LL K 2)
private def twistedQuotient (K : Type u) [Field K] {N : (JJ K).Modules} (p : N ⟶ OO K) :
    TT K N ⟶ LL K 2 :=
  (TauCeti.SheafOfModules.tensorProductRightFunctor (JJ K).sheaf (LL K 2)).map p ≫
    (TauCeti.SheafOfModules.tensorProductUnitIsoLeft (JJ K).sheaf (LL K 2)).hom
private abbrev qsec (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K)
    (hQ : Q ∈ EPIPaperISexticProj.grade K 2) : Γ(LL K 2,⊤) :=
  Proj.toTwistingSheaf (EPIPaperISexticProj.grade K) rfl ⊤ ⟨Q,hQ⟩
private abbrev shift2 (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K)
    (hQ : Q ∈ EPIPaperISexticProj.grade K 2) : LL K (-2) ⟶ OO K :=
  negativeHomogeneousMultiplication (EPIPaperISexticProj.grade K) Q hQ
private abbrev shift4 (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K)
    (hQ : Q ∈ EPIPaperISexticProj.grade K 2) : LL K (-4) ⟶ LL K (-2) :=
  signedHomogeneousShift (EPIPaperISexticProj.grade K) Q hQ (-4)

set_option linter.unusedVariables false in
def original_binary_normal_class_of_proper_section_pencil_literalStatement : Prop :=
  ∀ (K : Type u) [Field K] (N : (JJ K).Modules) (i : LL K (-4) ⟶ N) (p : N ⟶ OO K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact)
    (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ EPIPaperISexticProj.grade K 2)
    (h₁ : Q₁ ∈ EPIPaperISexticProj.grade K 2)
    (hCover : Proj.basicOpen (EPIPaperISexticProj.grade K) Q₀ ⊔
      Proj.basicOpen (EPIPaperISexticProj.grade K) Q₁ = ⊤)
    (s₀ s₁ : Γ(TT K N,⊤))
    (hs₀ : (twistedQuotient K p).app ⊤ s₀ = qsec K Q₀ h₀)
    (hs₁ : (twistedQuotient K p).app ⊤ s₁ = qsec K Q₁ h₁)
    (hProper : ∃ (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ EPIPaperISexticProj.grade K 2),
      ¬ ∃ s : Γ(TT K N,⊤), (twistedQuotient K p).app ⊤ s = qsec K Q hQ),
    let j : LL K (-4) ⟶ BB K := biprod.lift (-(shift4 K Q₁ h₁)) (shift4 K Q₀ h₀)
    let q : BB K ⟶ OO K := biprod.desc (shift2 K Q₀ h₀) (shift2 K Q₁ h₁)
    ∃ (hz : j ≫ q = 0) (hEuler : (ShortComplex.mk j q hz).ShortExact)
      (a : LL K (-4) ≅ LL K (-4)) (e : BB K ≅ N),
      e.hom = biprod.desc ((original_binary_hom_twisted_sections_equiv K N).symm s₀)
        ((original_binary_hom_twisted_sections_equiv K N).symm s₁) ∧
      j ≫ e.hom = a.hom ≫ i ∧ e.hom ≫ p = q ∧
      hEuler.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) = hN.extClass

end EPIPaperI.OriginalBinarySectionPencilNormalClass
