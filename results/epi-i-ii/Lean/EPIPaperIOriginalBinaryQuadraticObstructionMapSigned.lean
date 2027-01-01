import EPIPaperIOriginalBinaryQuadraticTensorMapNamed
import BiranIINativeSheafifiedRawArrowValue
import EPIActualSiteTensorPureFrameTransport
import EPIProjSignedHomogeneousShift

/-! Paper I, Lemma 2.4: the actual native quadratic tensor map, followed by the actual signed
multiplication iso O(-4)⊗O(2)≅O(-2), is exactly the original signed homogeneous multiplication
map, not a generic scalar or a model sheaf. Read it on the literal pure tensor on each actual
open. -/
namespace EPIPaperI.OriginalBinaryQuadraticObstructionMapSigned
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ProjSignedHomogeneousShift
open BiranII.NativeSheafifiedRawArrowValue
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryTwistedNormalRow
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection)
open EPIPaperI.OriginalBinaryQuadraticTensorMapNaturality
open EPIPaperI.OriginalBinaryQuadraticTensorMapNamed
open scoped AlgebraicGeometry TensorProduct
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private abbrev raw (K : Type u) [Field K] (M N : (J K).Modules) :=
  MonoidalCategory.tensorObj (C := NativeRaw (J K)) M.val N.val

private theorem rightUnit_pure (K : Type u) [Field K] (M : (J K).Modules)
    (U : (J K).Opens) (s : Γ(M,U)) (r : Γ(J K,U)) :
    Scheme.Modules.Hom.app (X := J K)
      (TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M).hom U
      (pureSection M (O K) U s r) = r • s := by
  let g : raw K M (O K) ⟶ M.val := (ρ_ M.val).hom
  have hMap : (TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M).hom =
      nativeSheafifiedRawArrow g := by
    change 𝟙 ((Sh (J K)).obj (raw K M (O K))) ≫ nativeSheafifiedRawArrow g =
      nativeSheafifiedRawArrow g
    exact Category.id_comp _
  have hv : g.app (op U) (s ⊗ₜ[Γ(J K,U)] r) = r • s := by
    let MU : ModuleCat.{u} (Γ(J K,U)) := M.val.obj (op U)
    exact ModuleCat.MonoidalCategory.rightUnitor_hom_apply
      (R := Γ(J K,U)) (M := MU) s r
  have hRead : (nativeSheafifiedRawArrow g).val.app (op U)
      (pureSection M (O K) U s r) = r • s := by
    change (nativeSheafifiedRawArrow g).val.app (op U)
      ((eta (raw K M (O K))).app (op U) (s ⊗ₜ[Γ(J K,U)] r)) = _
    exact (actual_native_sheafified_raw_arrow_value g U (s ⊗ₜ[Γ(J K,U)] r)).trans hv
  exact (congrArg (fun f : T K M (O K) ⟶ M =>
    f.val.app (op U) (pureSection M (O K) U s r)) hMap).trans hRead

private theorem rightUnit_inv_pure (K : Type u) [Field K] (M : (J K).Modules)
    (U : (J K).Opens) (s : Γ(M,U)) :
    Scheme.Modules.Hom.app (X := J K)
      (TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M).inv U s =
      pureSection M (O K) U s (1 : Γ(J K,U)) := by
  let r : T K M (O K) ≅ M := TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M
  let w := pureSection M (O K) U s (1 : Γ(J K,U))
  have h : r.hom.val.app (op U) w = s :=
    (rightUnit_pure K M U s (1 : Γ(J K,U))).trans (one_smul _ s)
  have h₀ := congrArg (fun f : T K M (O K) ⟶ T K M (O K) => f.val.app (op U) w) r.hom_inv_id
  change r.inv.val.app (op U) (r.hom.val.app (op U) w) = w at h₀
  exact (congrArg (fun z : Γ(M,U) => r.inv.val.app (op U) z) h).symm.trans h₀

private theorem namedTensorLeftMap_pure (K : Type u) [Field K]
    (M : (J K).Modules) {N N' : (J K).Modules} (g : N ⟶ N')
    (U : (J K).Opens) (s : Γ(M,U)) (t : Γ(N,U)) :
    (originalBinaryNamedTensorMapLeft K M (N := N) (N' := N') g).app U
      (pureSection M N U s t) = pureSection M N' U s (g.app U t) := by
  let f : raw K M N ⟶ raw K M N' := M.val ◁ g.val
  have hv : f.app (op U) (s ⊗ₜ[Γ(J K,U)] t) =
      s ⊗ₜ[Γ(J K,U)] (g.app U t) := rfl
  change ((Sh (J K)).map f).val.app (op U)
    ((eta (raw K M N)).app (op U) (s ⊗ₜ[Γ(J K,U)] t)) = _
  exact (sheafification_map_native_pure_input f U (s ⊗ₜ[Γ(J K,U)] t)).trans
    (congrArg ((eta (raw K M N')).app (op U)).hom hv)

private theorem minusFourPlusTwoPair_pure (K : Type u) [Field K]
    (U : (J K).Opens) (s : Γ(L K (-4),U)) (t : Γ(L K 2,U)) :
    (originalBinaryMinusFourPlusTwoPair K).hom.app U
      (pureSection (L K (-4)) (L K 2) U s t) =
      Proj.twistingSheaf.mul (G K) U (-4) 2 s t := by
  let g : raw K (L K (-4)) (L K 2) ⟶ (L K (-2)).val :=
    Proj.twistingSheaf.nativeSignedTensorPresheafHom (G K) (-4) 2
  simp only [originalBinaryMinusFourPlusTwoPair, Proj.twistingSheaf.nativeSignedProjTensorIso_hom,
    TauCeti.SheafOfModules.tensorProductIso, Iso.refl_hom]
  change (nativeSheafifiedRawArrow g).val.app (op U)
    ((eta (raw K (L K (-4)) (L K 2))).app (op U) (s ⊗ₜ[Γ(J K,U)] t)) = _
  have hv : g.app (op U) (s ⊗ₜ[Γ(J K,U)] t) =
      Proj.twistingSheaf.mul (G K) U (-4) 2 s t := rfl
  exact (actual_native_sheafified_raw_arrow_value g U (s ⊗ₜ[Γ(J K,U)] t)).trans hv

theorem original_binary_quadratic_obstruction_map_signed
    (K : Type u) [Field K] (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2) :
    originalBinaryQuadraticTensorMap K Q hQ (L K (-4)) ≫
        (originalBinaryMinusFourPlusTwoPair K).hom =
      signedHomogeneousShift (G K) Q hQ (-4) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  let M : (J K).Modules := L K (-4)
  let H : (J K).Modules := L K 2
  let q : O K ⟶ H := H.unitHomEquivTop.symm (qSection K Q hQ)
  let r : T K M (O K) ≅ M := TauCeti.SheafOfModules.tensorProductUnitIsoRight (J K).sheaf M
  let g : T K M (O K) ⟶ T K M H :=
    originalBinaryNamedTensorMapLeft K M (N := O K) (N' := H) q
  let a : T K M H ≅ L K (-2) := originalBinaryMinusFourPlusTwoPair K
  change a.hom.app U ((originalBinaryQuadraticTensorMap K Q hQ M).app U s) =
    (signedHomogeneousShift (G K) Q hQ (-4)).app U s
  have hNamed : originalBinaryQuadraticTensorMap K Q hQ M = r.inv ≫ g :=
    original_binary_quadratic_tensor_map_named K Q hQ M
  have hq : q.app U (1 : Γ(J K,U)) = H.presheaf.map U.leTop.op (qSection K Q hQ) :=
    (Scheme.Modules.unitHomEquivTop_symm_val_app H (qSection K Q hQ) U
      (1 : Γ(J K,U))).trans (one_smul _ _)
  calc
    _ = a.hom.app U ((r.inv ≫ g).app U s) :=
      congrArg (fun f : M ⟶ T K M H => a.hom.app U (f.app U s)) hNamed
    _ = a.hom.app U (g.app U (r.inv.app U s)) := rfl
    _ = a.hom.app U (g.app U (pureSection M (O K) U s (1 : Γ(J K,U)))) :=
      congrArg (fun z : Γ(T K M (O K),U) => a.hom.app U (g.app U z))
        (rightUnit_inv_pure K M U s)
    _ = a.hom.app U (pureSection M H U s (q.app U (1 : Γ(J K,U)))) :=
      congrArg (fun z : Γ(T K M H,U) => a.hom.app U z)
        (namedTensorLeftMap_pure K M q U s (1 : Γ(J K,U)))
    _ = Proj.twistingSheaf.mul (G K) U (-4) 2 s (q.app U (1 : Γ(J K,U))) :=
      minusFourPlusTwoPair_pure K U s (q.app U (1 : Γ(J K,U)))
    _ = Proj.twistingSheaf.mul (G K) U (-4) 2 s
        (H.presheaf.map U.leTop.op (qSection K Q hQ)) :=
      congrArg (fun z : Γ(H,U) => Proj.twistingSheaf.mul (G K) U (-4) 2 s z) hq
    _ = _ := rfl

end
end EPIPaperI.OriginalBinaryQuadraticObstructionMapSigned
