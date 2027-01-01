import EPIPaperIOriginalBinaryQuadraticTwistedReadback
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! Paper I, Lemma 2.4: twist the same actual normal short exact row O(-4)→N→O by O(2). Both end
identifications are actual native multiplication/unitor maps, and the middle quotient is
precisely the native quotient already used in the H⁰ pencil criterion. No geometric construction
or δ is asserted. -/
namespace EPIPaperI.OriginalBinaryTwistedNormalRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient leftUnit)
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem shortExact_of_three_iso_commutations
    {C : Type*} [Category* C] [HasZeroMorphisms C] {S : ShortComplex C} (hS : S.ShortExact)
    {A B D : C} (a : S.X₁ ≅ A) (b : S.X₂ ≅ B) (c : S.X₃ ≅ D)
    (f : A ⟶ B) (g : B ⟶ D)
    (hf : a.hom ≫ f = S.f ≫ b.hom) (hg : b.hom ≫ g = S.g ≫ c.hom) :
    ∃ hz : f ≫ g = 0, (ShortComplex.mk f g hz).ShortExact := by
  have hz : f ≫ g = 0 := by
    apply (cancel_epi a.hom).1
    calc
      a.hom ≫ (f ≫ g) = (a.hom ≫ f) ≫ g := (Category.assoc _ _ _).symm
      _ = (S.f ≫ b.hom) ≫ g := congrArg (fun z => z ≫ g) hf
      _ = S.f ≫ (b.hom ≫ g) := Category.assoc _ _ _
      _ = S.f ≫ (S.g ≫ c.hom) := congrArg (fun z => S.f ≫ z) hg
      _ = a.hom ≫ 0 := by rw [← Category.assoc,S.zero,zero_comp,comp_zero]
  let T := ShortComplex.mk f g hz
  let e : S ≅ T := ShortComplex.isoMk a b c hf hg
  exact ⟨hz,ShortComplex.shortExact_of_iso e hS⟩

variable (K : Type u) [Field K]

def originalBinaryMinusFourPlusTwoPair :
    T K (L K (-4)) (L K 2) ≅ L K (-2) :=
  Proj.twistingSheaf.nativeSignedProjTensorIso (𝒜 := G K)
    (fun i : Fin 2 => MvPolynomial.X i)
    (fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i))
    (EPIPaperISexticProj.literalOriginalSource_standardCover K) (-4) 2

def actualTwistedNormalLeft {N : (J K).Modules} (i : L K (-4) ⟶ N) :
    L K (-2) ⟶ T K N (L K 2) :=
  (originalBinaryMinusFourPlusTwoPair K).inv ≫ namedTwistMap K i

theorem original_binary_twisted_normal_row_shortExact
    {N : (J K).Modules} (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (hi : i ≫ p = 0) (hN : (ShortComplex.mk i p hi).ShortExact) :
    ∃ hz : actualTwistedNormalLeft K i ≫ actualTwistedQuotient K p = 0,
      (ShortComplex.mk (actualTwistedNormalLeft K i) (actualTwistedQuotient K p) hz).ShortExact := by
  let H := L K 2
  let A := L K (-2)
  let a : H ⊗ A ≅ 𝟙_ (J K).Modules := monoidalToNamed K H A ≪≫ plusMinusPair K
  let b : A ⊗ H ≅ 𝟙_ (J K).Modules := monoidalToNamed K A H ≪≫ minusPlusPair K
  let E := tensorRightEquivalenceOfIso a b
  let F : (J K).Modules ⥤ (J K).Modules := tensorRight H
  let _ : F.IsEquivalence := by
    change E.functor.IsEquivalence
    exact E.isEquivalence_functor
  let S := ShortComplex.mk i p hi
  let R := S.map F
  have hR : R.ShortExact := hN.map_of_exact F
  let u₁ := monoidalToNamed K (L K (-4)) H
  let u₂ := monoidalToNamed K N H
  let u₃ := monoidalToNamed K (O K) H
  let e₁ : R.X₁ ≅ A := u₁ ≪≫ originalBinaryMinusFourPlusTwoPair K
  let e₂ : R.X₂ ≅ T K N H := u₂
  let e₃ : R.X₃ ≅ H := u₃ ≪≫ leftUnit K
  have h₁ : e₁.hom ≫ actualTwistedNormalLeft K i = R.f ≫ e₂.hom := by
    let e := originalBinaryMinusFourPlusTwoPair K
    let f := namedTwistMap K i
    change (u₁.hom ≫ e.hom) ≫ (e.inv ≫ f) = (i ▷ H) ≫ u₂.hom
    exact (Category.assoc u₁.hom e.hom (e.inv ≫ f)).trans
      ((congrArg (fun z => u₁.hom ≫ z) (Iso.hom_inv_id_assoc e f)).trans
        (monoidalToNamed_natural_right K i).symm)
  have h₂ : e₂.hom ≫ actualTwistedQuotient K p = R.g ≫ e₃.hom := by
    let g := namedTwistMap K p
    let u := (leftUnit K).hom
    change u₂.hom ≫ (g ≫ u) = (p ▷ H) ≫ (u₃.hom ≫ u)
    exact (Category.assoc u₂.hom g u).symm.trans
      ((congrArg (fun z => z ≫ u) (monoidalToNamed_natural_right K p).symm).trans
        (Category.assoc (p ▷ H) u₃.hom u))
  exact shortExact_of_three_iso_commutations hR e₁ e₂ e₃ _ _ h₁ h₂

end
end EPIPaperI.OriginalBinaryTwistedNormalRow
