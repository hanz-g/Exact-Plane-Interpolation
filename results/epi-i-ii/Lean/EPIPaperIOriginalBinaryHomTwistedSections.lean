import BiranIINativeSignedProjTensorIso
import EPIPaperISexticOriginalSourceStandardCharts
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import Mathlib.CategoryTheory.HomCongr

/-! Paper I, Lemma 2.4, the actual identified binary projective normal-module twist. Tensor
multiplication by the native quadratic twist is an equivalence: Hom(O(-2),N) is Γ(N⊗O(2),⊤),
naturally in N. No normal extension class, lift, balancing, or marked arc is assumed here. -/

namespace EPIPaperI.OriginalBinaryHomTwistedSections
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

abbrev G := EPIPaperISexticProj.grade K
abbrev J := Proj (G K)
abbrev O : (J K).Modules := SheafOfModules.unit (J K).ringCatSheaf
abbrev L (n : ℤ) : (J K).Modules := Proj.twistingSheaf (G K) n

abbrev T (M N : (J K).Modules) : (J K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (J K).sheaf M N

def namedTwistMap {M N : (J K).Modules} (f : M ⟶ N) :
    T K M (L K 2) ⟶ T K N (L K 2) :=
  (TauCeti.SheafOfModules.tensorProductRightFunctor (J K).sheaf (L K 2)).map f

def minusPlusPair : T K (L K (-2)) (L K 2) ≅ O K :=
  (Proj.twistingSheaf.nativeSignedProjTensorIso (𝒜 := G K)
    (fun i : Fin 2 => MvPolynomial.X i)
    (fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i))
    (EPIPaperISexticProj.literalOriginalSource_standardCover K) (-2) 2) ≪≫
  (Proj.unitIsoTwistingSheafZero (G K)).symm

def plusMinusPair : T K (L K 2) (L K (-2)) ≅ O K :=
  (Proj.twistingSheaf.nativeSignedProjTensorIso (𝒜 := G K)
    (fun i : Fin 2 => MvPolynomial.X i)
    (fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i))
    (EPIPaperISexticProj.literalOriginalSource_standardCover K) 2 (-2)) ≪≫
  (Proj.unitIsoTwistingSheafZero (G K)).symm

def monoidalToNamed (M N : (J K).Modules) : M ⊗ N ≅ T K M N :=
  M.tensorUnderlyingIso N

theorem monoidalToNamed_natural_right {M N : (J K).Modules} (f : M ⟶ N) :
    (f ▷ L K 2) ≫ (monoidalToNamed K N (L K 2)).hom =
      (monoidalToNamed K M (L K 2)).hom ≫ namedTwistMap K f := by
  change (f ▷ L K 2) ≫ (N.tensorUnderlyingIso (L K 2)).hom =
    (M.tensorUnderlyingIso (L K 2)).hom ≫
      (PresheafOfModules.sheafification (𝟙 (J K).ringCatSheaf.obj)).map
        (f.val ▷ (L K 2).val)
  let H := L K 2
  let F := PresheafOfModules.sheafification (𝟙 (J K).ringCatSheaf.obj)
  let a : M ⊗ H ≅ T K M H := M.tensorUnderlyingIso H
  let b : N ⊗ H ≅ T K N H := N.tensorUnderlyingIso H
  have h₁ : f ⊗ₘ 𝟙 H = f ▷ H := tensorHom_id f H
  let hId : SheafOfModules.Hom H H := 𝟙 H
  have h₂ : f.val ⊗ₘ hId.val = f.val ▷ H.val :=
    (congrArg (fun g : H.val ⟶ H.val => f.val ⊗ₘ g)
      (SheafOfModules.id_val H)).trans (tensorHom_id f.val H.val)
  let z₀ : M ⊗ H ⟶ T K N H := (f ▷ H) ≫ b.hom
  let z₁ : M ⊗ H ⟶ T K N H := (f ⊗ₘ 𝟙 H) ≫ b.hom
  let z₂ : M ⊗ H ⟶ T K N H := a.hom ≫ F.map (f.val ⊗ₘ hId.val)
  let z₃ : M ⊗ H ⟶ T K N H := a.hom ≫ F.map (f.val ▷ H.val)
  have hz₁ : z₀ = z₁ :=
    congrArg (fun q : M ⊗ H ⟶ N ⊗ H => q ≫ b.hom) h₁.symm
  have hz₂ : z₁ = z₂ :=
    SheafOfModules.tensorUnderlyingIso_naturality f (𝟙 H)
  have hz₃ : z₂ = z₃ :=
    congrArg (fun q : M.val ⊗ H.val ⟶ N.val ⊗ H.val => a.hom ≫ F.map q) h₂
  exact Eq.trans hz₁ (Eq.trans hz₂ hz₃)

def original_binary_hom_twisted_sections_equiv (N : (J K).Modules) :
    (L K (-2) ⟶ N) ≃ Γ(T K N (L K 2), ⊤) := by
  let a : (L K 2) ⊗ (L K (-2)) ≅ 𝟙_ (J K).Modules :=
    monoidalToNamed K (L K 2) (L K (-2)) ≪≫ plusMinusPair K
  let b : (L K (-2)) ⊗ (L K 2) ≅ 𝟙_ (J K).Modules :=
    monoidalToNamed K (L K (-2)) (L K 2) ≪≫ minusPlusPair K
  let E := tensorRightEquivalenceOfIso a b
  let e : (L K (-2) ⟶ N) ≃ ((L K (-2)) ⊗ (L K 2) ⟶ N ⊗ (L K 2)) :=
    E.fullyFaithfulFunctor.homEquiv
  exact (e.trans (b.homCongr (monoidalToNamed K N (L K 2)))).trans
    (T K N (L K 2)).unitHomEquivTop

theorem original_binary_hom_twisted_sections_equiv_apply
    (N : (J K).Modules) (f : L K (-2) ⟶ N) :
    original_binary_hom_twisted_sections_equiv K N f =
      (T K N (L K 2)).unitHomEquivTop ((minusPlusPair K).inv ≫ namedTwistMap K f) := by
  let H := L K 2
  let a := minusPlusPair K
  let i := monoidalToNamed K (L K (-2)) H
  let j := monoidalToNamed K N H
  let Φ : (O K ⟶ T K N H) ≃ Γ(T K N H,⊤) := (T K N H).unitHomEquivTop
  change Φ ((a.inv ≫ i.inv) ≫ (f ▷ H) ≫ j.hom) = Φ (a.inv ≫ namedTwistMap K f)
  apply congrArg Φ
  calc
    _ = a.inv ≫ i.inv ≫ ((f ▷ H) ≫ j.hom) :=
      Category.assoc a.inv i.inv ((f ▷ H) ≫ j.hom)
    _ = a.inv ≫ i.inv ≫ (i.hom ≫ namedTwistMap K f) :=
      congrArg (fun q => a.inv ≫ i.inv ≫ q) (monoidalToNamed_natural_right K f)
    _ = _ := congrArg (fun q => a.inv ≫ q) (Iso.inv_hom_id_assoc i (namedTwistMap K f))

theorem original_binary_hom_twisted_sections_equiv_natural
    {M N : (J K).Modules} (f : L K (-2) ⟶ M) (p : M ⟶ N) :
    original_binary_hom_twisted_sections_equiv K N (f ≫ p) =
      (namedTwistMap K p).app ⊤ (original_binary_hom_twisted_sections_equiv K M f) := by
  calc
    _ = (T K N (L K 2)).unitHomEquivTop
          ((minusPlusPair K).inv ≫ namedTwistMap K (f ≫ p)) :=
      original_binary_hom_twisted_sections_equiv_apply K N (f ≫ p)
    _ = (T K N (L K 2)).unitHomEquivTop
          (((minusPlusPair K).inv ≫ namedTwistMap K f) ≫ namedTwistMap K p) := by
      let H := L K 2
      let Φ : (O K ⟶ T K N H) ≃ Γ(T K N H,⊤) := (T K N H).unitHomEquivTop
      let a := (minusPlusPair K).inv
      have hm : namedTwistMap K (f ≫ p) = namedTwistMap K f ≫ namedTwistMap K p :=
        (TauCeti.SheafOfModules.tensorProductRightFunctor (J K).sheaf H).map_comp f p
      change Φ (a ≫ namedTwistMap K (f ≫ p)) =
        Φ ((a ≫ namedTwistMap K f) ≫ namedTwistMap K p)
      exact congrArg Φ ((congrArg (fun q => a ≫ q) hm).trans
        (Category.assoc a (namedTwistMap K f) (namedTwistMap K p)).symm)
    _ = _ := by
      rw [Scheme.Modules.unitHomEquivTop_comp, ← original_binary_hom_twisted_sections_equiv_apply]

end
end EPIPaperI.OriginalBinaryHomTwistedSections
