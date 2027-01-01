import EPIPaperIOriginalBinaryQuadraticTensorMapNaturality

/-! Paper I, Lemma 2.4: identify the same actual quadratic tensor map with the named sheafified
tensor functor on the second factor, after the actual right unit isomorphism. This gives its
precise sectionwise pure tensor readback. -/
namespace EPIPaperI.OriginalBinaryQuadraticTensorMapNamed
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection)
open EPIPaperI.OriginalBinaryQuadraticTensorMapNaturality
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

/-! The actual left tensor functor map with arbitrary source and target
modules. Naming this generic expression avoids re-elaborating the
dependent projective bundle category when the two specific line
objects O and O(2) are substituted. -/
def originalBinaryNamedTensorMapLeft (K : Type u) [Field K]
    (M : (J K).Modules) {N N' : (J K).Modules} (g : N ⟶ N') :
    T K M N ⟶ T K M N' :=
  (TauCeti.SheafOfModules.tensorProductLeftFunctor (J K).sheaf M).map g

private theorem monoidalToNamed_natural_left (K : Type u) [Field K]
    (M : (J K).Modules) {N N' : (J K).Modules} (g : N ⟶ N') :
    (M ◁ g) ≫ (monoidalToNamed K M N').hom =
      (monoidalToNamed K M N).hom ≫ originalBinaryNamedTensorMapLeft K M (N := N) (N' := N') g := by
  change (M ◁ g) ≫ (M.tensorUnderlyingIso N').hom =
    (M.tensorUnderlyingIso N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (J K).ringCatSheaf.obj)).map (M.val ◁ g.val)
  let F := PresheafOfModules.sheafification (𝟙 (J K).ringCatSheaf.obj)
  let a : M ⊗ N ≅ T K M N := M.tensorUnderlyingIso N
  let b : M ⊗ N' ≅ T K M N' := M.tensorUnderlyingIso N'
  have h₁ : 𝟙 M ⊗ₘ g = M ◁ g := id_tensorHom M g
  let hId : SheafOfModules.Hom M M := 𝟙 M
  have h₂ : hId.val ⊗ₘ g.val = M.val ◁ g.val :=
    (congrArg (fun f : M.val ⟶ M.val => f ⊗ₘ g.val)
      (SheafOfModules.id_val M)).trans (id_tensorHom M.val g.val)
  let z₀ : M ⊗ N ⟶ T K M N' := (M ◁ g) ≫ b.hom
  let z₁ : M ⊗ N ⟶ T K M N' := (𝟙 M ⊗ₘ g) ≫ b.hom
  let z₂ : M ⊗ N ⟶ T K M N' := a.hom ≫ F.map (hId.val ⊗ₘ g.val)
  let z₃ : M ⊗ N ⟶ T K M N' := a.hom ≫ F.map (M.val ◁ g.val)
  have hz₁ : z₀ = z₁ :=
    congrArg (fun f : M ⊗ N ⟶ M ⊗ N' => f ≫ b.hom) h₁.symm
  have hz₂ : z₁ = z₂ := SheafOfModules.tensorUnderlyingIso_naturality (𝟙 M) g
  have hz₃ : z₂ = z₃ :=
    congrArg (fun f : M.val ⊗ N.val ⟶ M.val ⊗ N'.val => a.hom ≫ F.map f) h₂
  exact Eq.trans hz₁ (Eq.trans hz₂ hz₃)

private theorem namedRightUnit_hom_eq (K : Type u) [Field K] (M : (J K).Modules) :
    (monoidalToNamed K M (O K)).hom ≫
      (TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M).hom = (ρ_ M).hom := by
  let r := TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M
  let F := PresheafOfModules.sheafification (𝟙 (J K).ringCatSheaf.obj)
  have hN : r.hom =
      F.map (ρ_ M.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf M).hom := by
    change 𝟙 (T K M (O K)) ≫
        (F.map (ρ_ M.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf M).hom) =
      F.map (ρ_ M.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf M).hom
    exact Category.id_comp _
  have hT : (monoidalToNamed K M (O K)).hom =
      ((TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf M).inv ⊗ₘ
        (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf (O K)).inv) ≫
        Functor.LaxMonoidal.μ F M.val (O K).val :=
    SheafOfModules.tensorUnderlyingIso_hom (R := (J K).sheaf) M (O K)
  have hRightUnit : (ρ_ M).hom =
      ((TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf M).inv ⊗ₘ
        (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf (O K)).inv) ≫
        Functor.LaxMonoidal.μ F M.val (O K).val ≫
        F.map (ρ_ M.val).hom ≫ (TauCeti.SheafOfModules.sheafificationIso (J K).ringCatSheaf M).hom :=
    SheafOfModules.rightUnitor_hom_eq (R := (J K).sheaf) M
  exact (congrArg₂ (fun (f : M ⊗ O K ⟶ T K M (O K)) (g : T K M (O K) ⟶ M) => f ≫ g)
    hT hN).trans ((Category.assoc _ _ _).trans hRightUnit.symm)

private theorem namedRightUnit_inv_eq (K : Type u) [Field K] (M : (J K).Modules) :
    (ρ_ M).inv ≫ (monoidalToNamed K M (O K)).hom =
      (TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M).inv := by
  let r : T K M (O K) ≅ M := TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M
  let a : M ⊗ O K ≅ T K M (O K) := monoidalToNamed K M (O K)
  let f : M ⟶ T K M (O K) := (ρ_ M).inv ≫ a.hom
  have hf : f ≫ r.hom = 𝟙 M := by
    change ((ρ_ M).inv ≫ a.hom) ≫ r.hom = 𝟙 M
    calc
      _ = (ρ_ M).inv ≫ (a.hom ≫ r.hom) := Category.assoc _ _ _
      _ = (ρ_ M).inv ≫ (ρ_ M).hom :=
        congrArg (fun z : M ⊗ O K ⟶ M => (ρ_ M).inv ≫ z) (namedRightUnit_hom_eq K M)
      _ = _ := Iso.inv_hom_id _
  change f = r.inv
  calc
    f = f ≫ 𝟙 (T K M (O K)) := (Category.comp_id f).symm
    _ = f ≫ (r.hom ≫ r.inv) :=
      congrArg (fun z : T K M (O K) ⟶ T K M (O K) => f ≫ z) (Iso.hom_inv_id r).symm
    _ = (f ≫ r.hom) ≫ r.inv := (Category.assoc _ _ _).symm
    _ = 𝟙 M ≫ r.inv := congrArg (fun z : M ⟶ M => z ≫ r.inv) hf
    _ = _ := Category.id_comp _

theorem original_binary_quadratic_tensor_map_named
    (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2)
    (M : (J K).Modules) :
    let q : O K ⟶ L K 2 := (L K 2).unitHomEquivTop.symm (qSection K Q hQ)
    let r : T K M (O K) ≅ M := TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M
    let g : T K M (O K) ⟶ T K M (L K 2) := originalBinaryNamedTensorMapLeft K M (N := O K) (N' := L K 2) q
    originalBinaryQuadraticTensorMap K Q hQ M = r.inv ≫ g := by
  intro q r g
  let H : (J K).Modules := L K 2
  let a : M ⊗ O K ≅ T K M (O K) := monoidalToNamed K M (O K)
  let b : M ⊗ H ≅ T K M H := monoidalToNamed K M H
  change (ρ_ M).inv ≫ M ◁ q ≫ b.hom = r.inv ≫ g
  calc
    _ = (ρ_ M).inv ≫ (a.hom ≫ g) :=
      congrArg (fun f : M ⊗ O K ⟶ T K M H => (ρ_ M).inv ≫ f)
        (monoidalToNamed_natural_left K M q)
    _ = ((ρ_ M).inv ≫ a.hom) ≫ g := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f : M ⟶ T K M (O K) => f ≫ g) (namedRightUnit_inv_eq K M)

end
end EPIPaperI.OriginalBinaryQuadraticTensorMapNamed
