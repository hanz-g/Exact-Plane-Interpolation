import EPIPaperISexticOriginalCobleEiCubicFactorPulledValue
import EPIPaperISexticOriginalCobleEiCubicTensorProductData
import EPIActualNativeScaledProductFrameInclusion

/-! The actual choice of F/C² frame on Γ∪E_i, after passing to the
actual old E_i and its two genuine pulled ideal factors, reads as
the inverse of the prescribed old scalar times their native tensor
frame. This is the same product and Scheme.Modules.pullback isomorphism as the
normal square comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativePulledFrameUnit EPI.ActualNativePullbackSections
open EPI.ActualNativeRestrictedCommonFrame EPI.ActualOpenModuleFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev J := (originalCobleOldExceptionalIdeal K)^2
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem pull_LE_on_full_actual_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (U : Y.Opens) (s : Γ(M,U)) :
    actualNativePullSectionLE f M U (f ⁻¹ᵁ U) le_rfl s = actualNativePullSection f M U s := by
  let V := f ⁻¹ᵁ U
  let j : V ⟶ V := homOfLE le_rfl
  let a : Γ((Scheme.Modules.pullback f).obj M,V) := actualNativePullSection f M U s
  have hj : j = 𝟙 V := Subsingleton.elim _ _
  change ((Scheme.Modules.pullback f).obj M).presheaf.map j.op a = a
  rw [hj]
  exact ConcreteCategory.congr_hom (((Scheme.Modules.pullback f).obj M).presheaf.map_id (op V)) a

theorem original_coble_actual_Ei_cubic_tensor_frame_scaled_value
    (i : Fin 10) (U : (Y K).Opens) (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
    (e : (O (Y K)).restrict U.ι ≅ (D K i).sheaf.restrict U.ι)
    (F : OriginalCobleEiCubicTensorProductData K i)
    (A : U.toScheme.Opens)
    (eJ : O (U.ι ''ᵁ A).toScheme ≅ (J K).sheaf.restrict (U.ι ''ᵁ A).ι)
    (eG : O (U.ι ''ᵁ A).toScheme ≅ (G K).sheaf.restrict (U.ι ''ᵁ A).ι)
    (w : (Γ(Y K,U.ι ''ᵁ A))ˣ)
    (h : (↑w : Γ(Y K,U.ι ''ᵁ A)) *
      actualNativeIncludedIdealValue (D K i) (U.ι ''ᵁ A) (actualNativeRestrictedCommonFrameSection U e A) =
        actualNativeIncludedIdealValue (J K) (U.ι ''ᵁ A)
          (ambientCompatibleFrameSection (J K).sheaf (U.ι ''ᵁ A) eJ) *
        actualNativeIncludedIdealValue (G K) (U.ι ''ᵁ A)
          (ambientCompatibleFrameSection (G K).sheaf (U.ι ''ᵁ A) eG)) :
    let V : (Y K).Opens := U.ι ''ᵁ A
    let W : (E K i).Opens := (p K i) ⁻¹ᵁ V
    let eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf := originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e
    let T : (E K i).Modules := siteTensor ((Scheme.Modules.pullback (p K i)).obj (J K).sheaf) ((Scheme.Modules.pullback (p K i)).obj (G K).sheaf)
    let frame : O W.toScheme ≅ T.restrict W.ι :=
      actualNativePullbackTensorTargetFrame (p K i) (J K).sheaf (G K).sheaf V eJ eG
    let r : Γ(E K i,W) := (p K i).app V (↑w⁻¹ : Γ(Y K,V))
    (originalCobleEiActualCubicTensorFrame K i eZ F).hom.app W (1 : Γ(E K i,W)) =
      r • ambientCompatibleFrameSection T W frame := by
  let V := U.ι ''ᵁ A
  let f := p K i
  let W := f ⁻¹ᵁ V
  let P : (Y K).Modules ⥤ (E K i).Modules := Scheme.Modules.pullback f
  let T : (Y K).Modules := siteTensor (J K).sheaf (G K).sheaf
  let B : (E K i).Modules := siteTensor (P.obj (J K).sheaf) (P.obj (G K).sheaf)
  let eZ := originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e
  let E0 := originalCobleOldEiCubicFactorPullbackFrame K i eZ
  let hLE := original_coble_old_total_twice_Gamma_ideal_le_cubic K i
  let m : T ⟶ (D K i).sheaf := F.productIso.hom ≫ (J K*G K).sheafHomOfLE hLE
  let u := P.map ((J K*G K).sheafHomOfLE hLE)
  let _ : IsIso u := original_coble_old_Ei_Gamma_total_product_pulled_inclusion_isIso K i
  let c := ambientCompatibleFrameSection T V (actualNativeOpenTensorPairFrame (J K).sheaf (G K).sheaf V eJ eG)
  let cP := ambientCompatibleFrameSection (P.obj T) W
    (actualNativePullbackTensorSourceFrame f (J K).sheaf (G K).sheaf V eJ eG)
  let cB := ambientCompatibleFrameSection B W
    (actualNativePullbackTensorTargetFrame f (J K).sheaf (G K).sheaf V eJ eG)
  let s := actualNativeRestrictedCommonFrameSection U e A
  let r : Γ(E K i,W) := f.app V (↑w⁻¹ : Γ(Y K,V))
  have hs : s = (↑w⁻¹ : Γ(Y K,V)) • m.app V c :=
    actual_native_product_frame_into_larger_ideal_of_scaled_insertion (J K) (G K) (D K i) hLE
      F.productIso F.product_same_inclusion V eJ eG s w h
  have hC : cP = actualNativePullSection f T V c :=
    actual_pullback_open_frame_ambient_section f V T (actualNativeOpenTensorPairFrame (J K).sheaf (G K).sheaf V eJ eG)
  have hD : E0.hom.app W (1 : Γ(E K i,W)) = (P.map m).app W (r • cP) := by
    calc
      _ = actualNativePullSection f (D K i).sheaf V s :=
        (original_coble_actual_Ei_cubic_factor_pulled_value K i U a ha e A W le_rfl).trans
          (pull_LE_on_full_actual_preimage f (D K i).sheaf V s)
      _ = r • actualNativePullSection f (D K i).sheaf V (m.app V c) :=
        (congrArg (actualNativePullSection f (D K i).sheaf V) hs).trans
          (actualNativePullSection_mul f (D K i).sheaf V (↑w⁻¹ : Γ(Y K,V)) (m.app V c))
      _ = r • (P.map m).app W cP :=
        congrArg (fun x => r • x)
          ((actual_native_pull_section_map f m V c).symm.trans
            (congrArg ((P.map m).app W).hom hC.symm))
      _ = (P.map m).app W (r • cP) := ((P.map m).app_smul r cP).symm
  let k := P.mapIso F.productIso ≪≫ asIso u
  have hk : k.hom = P.map m := (P.map_comp F.productIso.hom ((J K*G K).sheafHomOfLE hLE)).symm
  have hInv : k.inv.app W (E0.hom.app W (1 : Γ(E K i,W))) = r • cP := by
    have hval : E0.hom.app W (1 : Γ(E K i,W)) = k.hom.app W (r • cP) :=
      hD.trans (congrArg (fun m : P.obj T ⟶ P.obj (D K i).sheaf => m.app W (r • cP)) hk.symm)
    exact (congrArg (k.inv.app W).hom hval).trans
      (congrArg (fun m : P.obj T ⟶ P.obj T => m.app W (r • cP)) k.hom_inv_id)
  have hMap : F.pullIso.hom.app W (r • cP) = r • cB := by
    let z : W ⟶ W := homOfLE le_rfl
    have hz : z = 𝟙 W := Subsingleton.elim _ _
    have h0 := F.pull_on_frames V eJ eG W le_rfl r
    change F.pullIso.hom.app W (r • (P.obj T).presheaf.map z.op cP) =
      r • B.presheaf.map z.op cB at h0
    rw [hz,op_id] at h0
    exact (congrArg (fun x => F.pullIso.hom.app W (r • x))
      (ConcreteCategory.congr_hom ((P.obj T).presheaf.map_id (op W)) cP)).symm.trans
        (h0.trans (congrArg (r • ·) (ConcreteCategory.congr_hom (B.presheaf.map_id (op W)) cB)))
  change F.pullIso.hom.app W (k.inv.app W (E0.hom.app W (1 : Γ(E K i,W)))) = r • cB
  exact (congrArg (F.pullIso.hom.app W).hom hInv).trans hMap

end EPIPaperISexticProj.E0AlgebraicSpecialization
