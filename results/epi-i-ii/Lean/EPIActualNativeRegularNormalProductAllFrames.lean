import EPIActualNativePullbackTensorAllFramesIso
import EPIActualNativePulledIncludedFrameAllOpens
import EPIActualNativeGlobalPrincipalProductFrameValue
import EPIActualNativeRegularIdealSiteTensorProductIso

/-! A single normalized product frame on the actual retained component:
the original principal product section, actual same-inclusion
pullback, and pure native tensor comparison determine its readback.
No arbitrary isomorphism of normal lines can change the normalization. -/
noncomputable section
namespace EPI.ActualNativeRegularProductNormalLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeRegularIdealProductSameInsertion
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_normal_product_iso_all_frame_values
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) (D : X.IdealSheafData)
    (hD : I.comap f = D) (hI : RegularPrincipalAroundEveryPoint I)
    (hJ : RegularPrincipalAroundEveryPoint J) (hR : RegularPrincipalAroundEveryPoint D)
    (s : Γ(Y,⊤)) (eT : O Y ≅ (I*J).sheaf)
    (hT : eT.hom ≫ (I*J).sheafι = (O Y).globalSectionsSmul s) :
    ∃ e : O X ≅ siteTensor D.sheaf ((pullback f).obj J.sheaf),
      ∀ (U : Y.Opens) (a : O U.toScheme ≅ I.sheaf.restrict U.ι)
        (b : O U.toScheme ≅ J.sheaf.restrict U.ι)
        (c : O (f ⁻¹ᵁ U).toScheme ≅ D.sheaf.restrict (f ⁻¹ᵁ U).ι),
        actualNativeIncludedIdealValue I U (ambientCompatibleFrameSection I.sheaf U a) *
          actualNativeIncludedIdealValue J U (ambientCompatibleFrameSection J.sheaf U b) =
            Y.presheaf.map U.leTop.op s →
        D.sheafι.app (f ⁻¹ᵁ U) (ambientCompatibleFrameSection D.sheaf (f ⁻¹ᵁ U) c) =
          f.app U (I.sheafι.app U (ambientCompatibleFrameSection I.sheaf U a)) →
        e.hom.app (f ⁻¹ᵁ U) (1 : Γ(X,f ⁻¹ᵁ U)) =
          ambientCompatibleFrameSection (siteTensor D.sheaf ((pullback f).obj J.sheaf)) (f ⁻¹ᵁ U)
            (actualNativeOpenTensorPairFrame D.sheaf ((pullback f).obj J.sheaf) (f ⁻¹ᵁ U)
              c (pullbackOpenFrame f U J.sheaf b)) := by
  obtain ⟨eP₀,heP₀⟩ := exists_actual_native_regular_ideal_site_tensor_product_iso I J hI hJ
  let eP : siteTensor I.sheaf J.sheaf ≅ (I*J).sheaf := eP₀
  have heP : eP.hom ≫ (I*J).sheafι =
      actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι := heP₀
  obtain ⟨eI,heI⟩ := exists_native_pullback_regular_ideal_iso_of_atlases f I D hD hI hR
  obtain ⟨eF,heF⟩ := actual_native_pullback_tensor_iso_on_all_frames f I.sheaf J.sheaf
    (ideal_hasNativeCofinalFrames I hI) (ideal_hasNativeCofinalFrames J hJ)
  let P := pullback f
  let N := P.obj J.sheaf
  let E : siteTensor (P.obj I.sheaf) N ≅ siteTensor D.sheaf N :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := N) eI
  let eY : O Y ≅ siteTensor I.sheaf J.sheaf := eT ≪≫ eP.symm
  let e : O X ≅ siteTensor D.sheaf N :=
    (pullbackUnitIso f).symm ≪≫ P.mapIso eY ≪≫ eF ≪≫ E
  refine ⟨e,?_⟩
  intro U a b c hEq hc
  let V := f ⁻¹ᵁ U
  let aJ := pullbackOpenFrame f U J.sheaf b
  let aI := pullbackOpenFrame f U I.sheaf a
  let bY := actualNativeOpenTensorPairFrame I.sheaf J.sheaf U a b
  let tY := ambientCompatibleFrameSection (siteTensor I.sheaf J.sheaf) U bY
  let tX := ambientCompatibleFrameSection (siteTensor (P.obj I.sheaf) N) V
    (actualNativePullbackTensorTargetFrame f I.sheaf J.sheaf U a b)
  let uX := ambientCompatibleFrameSection (P.obj (siteTensor I.sheaf J.sheaf)) V
    (actualNativePullbackTensorSourceFrame f I.sheaf J.sheaf U a b)
  have hP' : eP.hom.app U tY = eT.hom.app U (1 : Γ(Y,U)) :=
    actual_native_global_principal_product_frame_value I J s eP heP eT hT U a b hEq
  have hY : eY.hom.app U (1 : Γ(Y,U)) = tY := by
    change eP.inv.app U (eT.hom.app U (1 : Γ(Y,U))) = tY
    exact (congrArg (eP.inv.app U).hom hP'.symm).trans
      (congrArg (fun k : siteTensor I.sheaf J.sheaf ⟶ siteTensor I.sheaf J.sheaf => k.app U tY) eP.hom_inv_id)
  have hUnit : (pullbackUnitIso f).inv.app V (1 : Γ(X,V)) =
      actualNativePullSection f (O Y) U (1 : Γ(Y,U)) := by
    apply (ConcreteCategory.bijective_of_isIso ((pullbackUnitIso f).hom.app V)).injective
    have he : (pullbackUnitIso f).hom.app V
        ((pullbackUnitIso f).inv.app V (1 : Γ(X,V))) = (1 : Γ(X,V)) :=
      congrArg (fun k : O X ⟶ O X => k.app V (1 : Γ(X,V))) (pullbackUnitIso f).inv_hom_id
    exact he.trans (((map_one (f.app U).hom).symm).trans
      (actual_native_pullback_unit_on_all_open_sections f U (1 : Γ(Y,U))).symm)
  have hPull : (P.map eY.hom).app V ((pullbackUnitIso f).inv.app V (1 : Γ(X,V))) = uX := by
    rw [hUnit]
    have hn := actual_native_pull_section_map f eY.hom U (1 : Γ(Y,U))
    exact hn.trans ((congrArg (actualNativePullSection f (siteTensor I.sheaf J.sheaf) U) hY).trans
      (actual_pullback_open_frame_ambient_section f U (siteTensor I.sheaf J.sheaf) bY).symm)
  have hF := heF U a b V le_rfl (1 : Γ(X,V))
  have hj : (homOfLE (le_rfl : V ≤ V)).op = 𝟙 (op V) := Subsingleton.elim _ _
  rw [hj,one_smul,one_smul] at hF
  have h₀ : (P.obj (siteTensor I.sheaf J.sheaf)).presheaf.map (𝟙 (op V)) uX = uX :=
    ConcreteCategory.congr_hom ((P.obj (siteTensor I.sheaf J.sheaf)).presheaf.map_id (op V)) uX
  have h₁ : (siteTensor (P.obj I.sheaf) N).presheaf.map (𝟙 (op V)) tX = tX :=
    ConcreteCategory.congr_hom ((siteTensor (P.obj I.sheaf) N).presheaf.map_id (op V)) tX
  have hF' : eF.hom.app V uX = tX :=
    (congrArg (eF.hom.app V).hom h₀.symm).trans (hF.trans h₁)
  have hI' := actual_native_regular_pulled_ideal_same_inclusion_frame_value f I D eI heI U a c hc
  have hPure : tX = pureSection (P.obj I.sheaf) N V
      (ambientCompatibleFrameSection (P.obj I.sheaf) V aI)
      (ambientCompatibleFrameSection N V aJ) :=
    actual_native_open_tensor_pair_frame_is_pure (P.obj I.sheaf) N V aI aJ
  have hFinal : E.hom.app V tX =
      ambientCompatibleFrameSection (siteTensor D.sheaf N) V
        (actualNativeOpenTensorPairFrame D.sheaf N V c aJ) := by
    rw [hPure]
    exact (pureSection_tensorCongrLeft eI V _ _).trans
      ((congrArg (fun z => pureSection D.sheaf N V z (ambientCompatibleFrameSection N V aJ)) hI').trans
        (actual_native_open_tensor_pair_frame_is_pure D.sheaf N V c aJ).symm)
  change E.hom.app V (eF.hom.app V ((P.map eY.hom).app V
    ((pullbackUnitIso f).inv.app V (1 : Γ(X,V))))) = _
  exact (congrArg (E.hom.app V).hom ((congrArg (eF.hom.app V).hom hPull).trans hF')).trans hFinal

end EPI.ActualNativeRegularProductNormalLine
