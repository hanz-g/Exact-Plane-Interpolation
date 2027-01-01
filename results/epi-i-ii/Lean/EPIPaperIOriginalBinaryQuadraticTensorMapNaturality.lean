import EPIPaperIOriginalBinaryNormalBoundaryExact
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! Paper I, Lemma 2.4: multiply a true native module sheaf by the literal homogeneous quadratic
section via the actual tensor product. The map is natural in the sheaf and on the true structure
sheaf it is precisely the specified quadratic section morphism, not an arbitrary scalar. These
are the two native ingredients for naturality of the normal connecting map. -/
namespace EPIPaperI.OriginalBinaryQuadraticTensorMapNaturality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection leftUnit)
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

def originalBinaryQuadraticTensorMap (K : Type u) [Field K]
    (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2) (M : (J K).Modules) :
    M ⟶ T K M (L K 2) :=
  (ρ_ M).inv ≫ M ◁ ((L K 2).unitHomEquivTop.symm (qSection K Q hQ)) ≫
    (monoidalToNamed K M (L K 2)).hom

theorem original_binary_quadratic_tensor_map_natural
    (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2)
    {M N : (J K).Modules} (f : M ⟶ N) :
    originalBinaryQuadraticTensorMap K Q hQ M ≫ namedTwistMap K f =
      f ≫ originalBinaryQuadraticTensorMap K Q hQ N := by
  let H := L K 2
  let q : O K ⟶ H := H.unitHomEquivTop.symm (qSection K Q hQ)
  let a := monoidalToNamed K M H
  let b := monoidalToNamed K N H
  change ((ρ_ M).inv ≫ M ◁ q ≫ a.hom) ≫ namedTwistMap K f =
    f ≫ (ρ_ N).inv ≫ N ◁ q ≫ b.hom
  calc
    _ = (ρ_ M).inv ≫ M ◁ q ≫ (a.hom ≫ namedTwistMap K f) := by
      simp only [Category.assoc]
    _ = (ρ_ M).inv ≫ M ◁ q ≫ ((f ▷ H) ≫ b.hom) :=
      congrArg (fun z : M ⊗ H ⟶ T K N H => (ρ_ M).inv ≫ M ◁ q ≫ z)
        (monoidalToNamed_natural_right K f).symm
    _ = (ρ_ M).inv ≫ (M ◁ q ≫ f ▷ H) ≫ b.hom := by simp only [Category.assoc]
    _ = (ρ_ M).inv ≫ (f ▷ O K ≫ N ◁ q) ≫ b.hom :=
      congrArg (fun z : M ⊗ O K ⟶ N ⊗ H => (ρ_ M).inv ≫ z ≫ b.hom)
        (whisker_exchange f q)
    _ = ((ρ_ M).inv ≫ f ▷ O K) ≫ N ◁ q ≫ b.hom := by simp only [Category.assoc]
    _ = (f ≫ (ρ_ N).inv) ≫ N ◁ q ≫ b.hom :=
      congrArg (fun z : M ⟶ N ⊗ O K => z ≫ N ◁ q ≫ b.hom)
        (rightUnitor_inv_naturality f).symm
    _ = _ := by simp only [Category.assoc]

private theorem namedLeftUnit_hom_eq (K : Type u) [Field K] :
    (monoidalToNamed K (O K) (L K 2)).hom ≫ (leftUnit K).hom = (λ_ (L K 2)).hom := by
  let H := L K 2
  let F := PresheafOfModules.sheafification (𝟙 (J K).ringCatSheaf.obj)
  have hN : (leftUnit K).hom =
      F.map (λ_ H.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf H).hom := by
    change 𝟙 (T K (O K) H) ≫
        (F.map (λ_ H.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf H).hom) =
      F.map (λ_ H.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf H).hom
    exact Category.id_comp _
  have hT : (monoidalToNamed K (O K) H).hom =
      ((TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf (O K)).inv ⊗ₘ
        (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf H).inv) ≫
        Functor.LaxMonoidal.μ F (O K).val H.val :=
    SheafOfModules.tensorUnderlyingIso_hom (R := (J K).sheaf) (O K) H
  have hLeftUnit : (λ_ H).hom =
      ((TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf (O K)).inv ⊗ₘ
        (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf H).inv) ≫
        Functor.LaxMonoidal.μ F (O K).val H.val ≫
        F.map (λ_ H.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf H).hom :=
    SheafOfModules.leftUnitor_hom_eq (R := (J K).sheaf) H
  exact (congrArg₂ (fun (f : O K ⊗ H ⟶ T K (O K) H) (g : T K (O K) H ⟶ H) => f ≫ g)
    hT hN).trans ((Category.assoc _ _ _).trans hLeftUnit.symm)

theorem original_binary_quadratic_tensor_map_unit
    (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2) :
    originalBinaryQuadraticTensorMap K Q hQ (O K) ≫ (leftUnit K).hom =
      (L K 2).unitHomEquivTop.symm (qSection K Q hQ) := by
  let H := L K 2
  let q : O K ⟶ H := H.unitHomEquivTop.symm (qSection K Q hQ)
  let a := monoidalToNamed K (O K) H
  change ((ρ_ (O K)).inv ≫ O K ◁ q ≫ a.hom) ≫ (leftUnit K).hom = q
  calc
    _ = (ρ_ (O K)).inv ≫ O K ◁ q ≫ (a.hom ≫ (leftUnit K).hom) := by
      simp only [Category.assoc]
    _ = (ρ_ (O K)).inv ≫ O K ◁ q ≫ (λ_ H).hom :=
      congrArg (fun z : O K ⊗ H ⟶ H => (ρ_ (O K)).inv ≫ O K ◁ q ≫ z)
        (namedLeftUnit_hom_eq K)
    _ = (λ_ (O K)).inv ≫ O K ◁ q ≫ (λ_ H).hom :=
      congrArg (fun z : O K ⟶ O K ⊗ O K => z ≫ O K ◁ q ≫ (λ_ H).hom)
        (unitors_inv_equal (C := (J K).Modules)).symm
    _ = q := (id_whiskerLeft_symm q).symm

end
end EPIPaperI.OriginalBinaryQuadraticTensorMapNaturality
