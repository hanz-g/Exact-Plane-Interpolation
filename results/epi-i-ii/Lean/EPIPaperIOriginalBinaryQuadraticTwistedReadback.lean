import EPIPaperIOriginalBinaryHomTwistedSections
import EPIProjNegativeHomogeneousMultiplication
import BiranIINativeSiteTensorPureExt
import EPIActualSiteTensorPureFrameTransport
import EPIActualSiteTensorPureUnitTransport

/-! Paper I, Lemma 2.4: tensoring the actual quadratic morphism O(-2) → O with O(2) reads the
same homogeneous quadratic global section, via the signed multiplication pairing. No normal
geometry or lift assumption is used. -/
namespace EPIPaperI.OriginalBinaryQuadraticTwistedReadback
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open BiranII.NativeSheafifiedRawArrowValue BiranII.NativeSiteTensorPureExt
open EPIPaperI.OriginalBinaryHomTwistedSections
open scoped AlgebraicGeometry TensorProduct
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev raw (M N : (J K).Modules) :=
  MonoidalCategory.tensorObj (C := NativeRaw (J K)) M.val N.val

private theorem namedTwistMap_pure {M N : (J K).Modules} (f : M ⟶ N)
    (U : (J K).Opens) (s : Γ(M,U)) (t : Γ(L K 2,U)) :
    (namedTwistMap K f).app U (pureSection M (L K 2) U s t) =
      pureSection N (L K 2) U (f.app U s) t := by
  let g : raw K M (L K 2) ⟶ raw K N (L K 2) := f.val ▷ (L K 2).val
  have hv : g.app (op U) (s ⊗ₜ[Γ(J K,U)] t) =
      (f.app U s) ⊗ₜ[Γ(J K,U)] t := rfl
  change ((Sh (J K)).map g).val.app (op U)
    ((eta (raw K M (L K 2))).app (op U) (s ⊗ₜ[Γ(J K,U)] t)) = _
  exact (sheafification_map_native_pure_input g U (s ⊗ₜ[Γ(J K,U)] t)).trans
    (congrArg ((eta (raw K N (L K 2))).app (op U)).hom hv)

private def signedIso : T K (L K (-2)) (L K 2) ≅ L K 0 :=
  Proj.twistingSheaf.nativeSignedProjTensorIso (𝒜 := G K)
    (fun i : Fin 2 => MvPolynomial.X i)
    (fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i))
    (EPIPaperISexticProj.literalOriginalSource_standardCover K) (-2) 2

private theorem signedIso_pure (U : (J K).Opens)
    (s : Γ(L K (-2),U)) (t : Γ(L K 2,U)) :
    (signedIso K).hom.app U (pureSection (L K (-2)) (L K 2) U s t) =
      Proj.twistingSheaf.mul (G K) U (-2) 2 s t := by
  let g : raw K (L K (-2)) (L K 2) ⟶ (L K 0).val :=
    Proj.twistingSheaf.nativeSignedTensorPresheafHom (G K) (-2) 2
  simp only [signedIso, Proj.twistingSheaf.nativeSignedProjTensorIso_hom,
    TauCeti.SheafOfModules.tensorProductIso, Iso.refl_hom]
  change (nativeSheafifiedRawArrow g).val.app (op U)
    ((eta (raw K (L K (-2)) (L K 2))).app (op U) (s ⊗ₜ[Γ(J K,U)] t)) = _
  have hv : g.app (op U) (s ⊗ₜ[Γ(J K,U)] t) =
      Proj.twistingSheaf.mul (G K) U (-2) 2 s t := rfl
  exact (actual_native_sheafified_raw_arrow_value g U (s ⊗ₜ[Γ(J K,U)] t)).trans hv

theorem original_binary_minusPlusPair_pure (U : (J K).Opens)
    (s : Γ(L K (-2),U)) (t : Γ(L K 2,U)) :
    (minusPlusPair K).hom.app U (pureSection (L K (-2)) (L K 2) U s t) =
      (Proj.sectionsLinearEquivTwistingSheafZero (G K) U).symm
        (Proj.twistingSheaf.mul (G K) U (-2) 2 s t) := by
  let e : L K 0 ≅ O K := (Proj.unitIsoTwistingSheafZero (G K)).symm
  change e.hom.app U ((signedIso K).hom.app U
    (pureSection (L K (-2)) (L K 2) U s t)) = _
  exact (congrArg (fun z : Γ(L K 0,U) => e.hom.app U z) (signedIso_pure K U s t)).trans
    (Proj.unitIsoTwistingSheafZero_inv_app_apply (𝒜 := G K) U
      (Proj.twistingSheaf.mul (G K) U (-2) 2 s t))

abbrev P := MvPolynomial (Fin 2) K
abbrev qMap (Q : P K) (hQ : Q ∈ G K 2) : L K (-2) ⟶ O K :=
  negativeHomogeneousMultiplication (G K) Q hQ
abbrev qSection (Q : P K) (hQ : Q ∈ G K 2) : Γ(L K 2,⊤) :=
  homogeneousFrame (G K) Q hQ ⊤
abbrev leftUnit : T K (O K) (L K 2) ≅ L K 2 :=
  TauCeti.SheafOfModules.tensorProductUnitIsoLeft (J K).sheaf (L K 2)

def actualTwistedQuotient {N : (J K).Modules} (p : N ⟶ O K) :
    T K N (L K 2) ⟶ L K 2 :=
  namedTwistMap K p ≫ (leftUnit K).hom

theorem original_binary_quadratic_twisted_quotient_hom (Q : P K) (hQ : Q ∈ G K 2) :
    actualTwistedQuotient K (qMap K Q hQ) =
      (minusPlusPair K).hom ≫ (L K 2).unitHomEquivTop.symm (qSection K Q hQ) := by
  apply actual_native_site_tensor_hom_ext_pure
    (L K (-2)) (L K 2) (L K 2)
  intro U s t
  let r : Γ(J K,U) := (qMap K Q hQ).app U s
  let w : Γ(J K,U) := (Proj.sectionsLinearEquivTwistingSheafZero (G K) U).symm
    (Proj.twistingSheaf.mul (G K) U (-2) 2 s t)
  let θ : Γ(L K 2,U) := homogeneousFrame (G K) Q hQ U
  have hLeft : (actualTwistedQuotient K (qMap K Q hQ)).app U
      (pureSection (L K (-2)) (L K 2) U s t) = r • t := by
    rw [actualTwistedQuotient, Hom.comp_app, ConcreteCategory.comp_apply,
      namedTwistMap_pure]
    exact pureSection_tensorUnitIsoLeft (L K 2) U r t
  have hRight : ((minusPlusPair K).hom ≫
      (L K 2).unitHomEquivTop.symm (qSection K Q hQ)).app U
        (pureSection (L K (-2)) (L K 2) U s t) = w • θ := by
    let j : O K ⟶ L K 2 := (L K 2).unitHomEquivTop.symm (qSection K Q hQ)
    have hv : j.app U w = w • (L K 2).presheaf.map U.leTop.op (qSection K Q hQ) :=
      Scheme.Modules.unitHomEquivTop_symm_val_app (L K 2) (qSection K Q hQ) U w
    have hres : (L K 2).presheaf.map U.leTop.op (qSection K Q hQ) = θ :=
      Proj.res_toTwistingSheaf rfl U.leTop ⟨Q,hQ⟩
    change j.app U ((minusPlusPair K).hom.app U
      (pureSection (L K (-2)) (L K 2) U s t)) = _
    exact (congrArg (fun z : Γ(J K,U) => j.app U z)
      (original_binary_minusPlusPair_pure K U s t)).trans
      (hv.trans (congrArg (fun z : Γ(L K 2,U) => w • z) hres))
  refine hLeft.trans ((?_ : r • t = w • θ).trans hRight.symm)
  apply Proj.twistingSheaf.ext
  intro x
  have hr : (r.val x).val = s.val x * θ.val x := by
    change ((((qMap K Q hQ).app U s : Γ(J K,U)).val x).val) = _
    rw [negativeHomogeneousMultiplication_app]
    exact negativeHomogeneousMulLinear_val (G K) Q hQ U s x
  have hw : (w.val x).val = s.val x * t.val x :=
    (Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val (𝒜 := G K) U _ x).trans
      (Proj.twistingSheaf.mul_apply s t x)
  rw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.smul_apply, hr, hw]
  exact (mul_assoc (s.val x) (θ.val x) (t.val x)).trans
    ((congrArg (fun z => s.val x * z) (mul_comm (θ.val x) (t.val x))).trans
      (mul_assoc (s.val x) (t.val x) (θ.val x)).symm)

theorem original_binary_quadratic_twisted_quotient_section (Q : P K) (hQ : Q ∈ G K 2) :
    (leftUnit K).hom.app ⊤
      (original_binary_hom_twisted_sections_equiv K (O K) (qMap K Q hQ)) =
        qSection K Q hQ := by
  let H := L K 2
  let a := minusPlusPair K
  let M := T K (O K) H
  let b : T K (L K (-2)) H ⟶ M := namedTwistMap K (qMap K Q hQ)
  let u : M ⟶ H := (leftUnit K).hom
  let m : O K ⟶ M := a.inv ≫ b
  let Φ : (O K ⟶ H) ≃ Γ(H,⊤) := H.unitHomEquivTop
  let j : O K ⟶ H := Φ.symm (qSection K Q hQ)
  have h₁ : u.app ⊤ (original_binary_hom_twisted_sections_equiv K (O K) (qMap K Q hQ)) =
      u.app ⊤ (M.unitHomEquivTop m) :=
    congrArg (fun z : Γ(M,⊤) => u.app ⊤ z)
      (original_binary_hom_twisted_sections_equiv_apply K (O K) (qMap K Q hQ))
  have h₂ : u.app ⊤ (M.unitHomEquivTop m) = Φ (m ≫ u) :=
    (Scheme.Modules.unitHomEquivTop_comp M m u).symm
  have hq : actualTwistedQuotient K (qMap K Q hQ) = a.hom ≫ j :=
    original_binary_quadratic_twisted_quotient_hom K Q hQ
  have h₃ : m ≫ u = j :=
    (Category.assoc a.inv b u).trans
      ((congrArg (fun z : T K (L K (-2)) H ⟶ H => a.inv ≫ z) hq).trans
        (Iso.inv_hom_id_assoc a j))
  exact h₁.trans (h₂.trans ((congrArg Φ h₃).trans (Φ.apply_symm_apply (qSection K Q hQ))))

end
end EPIPaperI.OriginalBinaryQuadraticTwistedReadback
