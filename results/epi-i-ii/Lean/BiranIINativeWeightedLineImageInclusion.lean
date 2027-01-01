import BiranIINativeSiteTensorPureExt
import BiranIINativeWeightedLineDirectImage
import BiranIINativeIdealLineMultiplication

/-! The actual named projection formula square preserves inclusion
of the contracted weighted line into the actual unweighted pullback
line. Equality is on the sheaves themselves, not merely on ranks. -/
namespace BiranII.NativeWeightedLineImageInclusion
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections EPI.ActualOpenDualFrame
open BiranII.NativeIdealDirectImage BiranII.NativeProjectionFormulaArrow
open BiranII.NativeProjectionFormulaFramed BiranII.NativeIdealLineMultiplication
open BiranII.NativeSiteTensorPureExt
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_weighted_projection_inclusion_square
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules)
    (H : X.IdealSheafData) (K : Y.IdealSheafData)
    (eH : (pushforward p).obj H.sheaf ≅ K.sheaf)
    (hH : eH.hom ≫ K.sheafι ≫ nativeStructureDirectImage p =
      (pushforward p).map H.sheafι) :
    nativeProjectionFormulaArrow p T H.sheaf ≫
      (pushforward p).map (nativeIdealLineMultiplication H ((pullback p).obj T)) =
      (show siteTensor T ((pushforward p).obj H.sheaf) ≅ siteTensor T K.sheaf from
        TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := T) eH).hom ≫
        nativeIdealLineMultiplication K T ≫ (pullbackPushforwardAdjunction p).unit.app T := by
  let P := (pullback p).obj T
  let N := (pushforward p).obj H.sheaf
  let g := nativeProjectionFormulaArrow p T H.sheaf
  let e : siteTensor T N ≅ siteTensor T K.sheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := T) eH
  apply actual_native_site_tensor_hom_ext_pure T N ((pushforward p).obj P)
  intro U s m
  let V := p ⁻¹ᵁ U
  let mX : Γ(H.sheaf,V) := m
  let mK : Γ(K.sheaf,U) := eH.hom.app U m
  have hι : p.app U (K.sheafι.app U (eH.hom.app U m)) = H.sheafι.app V m := by
    have h := congrArg
      (fun q : N ⟶ (pushforward p).obj (SheafOfModules.unit X.ringCatSheaf) =>
        q.app U m) hH
    change (nativeStructureDirectImage p).app U (K.sheafι.app U (eH.hom.app U m)) =
      H.sheafι.app V m at h
    exact (actual_native_structure_direct_image_app p U
      (K.sheafι.app U (eH.hom.app U m))).symm.trans h
  have hg : g.app U (pureSection T N U s m) =
    pureSection P H.sheaf V (actualNativePullSection p T U s) m :=
      actual_native_projection_formula_on_pure p T H.sheaf U s m
  have he : e.hom.app U (pureSection T N U s m) =
    pureSection T K.sheaf U s (eH.hom.app U m) :=
      pureSection_tensorCongrRight eH U s m
  change (nativeIdealLineMultiplication H P).app V (g.app U (pureSection T N U s m)) =
    actualNativePullSection p T U
      ((nativeIdealLineMultiplication K T).app U (e.hom.app U (pureSection T N U s m)))
  have hg' : g.app U (pureSection T N U s m) =
      pureSection P H.sheaf V (actualNativePullSection p T U s) mX := hg
  have he' : e.hom.app U (pureSection T N U s m) =
      pureSection T K.sheaf U s mK := he
  let aX : Γ(X,V) := H.sheafι.app V mX
  let aK : Γ(Y,U) := K.sheafι.app U mK
  let sX : Γ(P,V) := actualNativePullSection p T U s
  have hι' : p.app U aK = aX := hι
  calc
    _ = (nativeIdealLineMultiplication H P).app V
          (pureSection P H.sheaf V (actualNativePullSection p T U s) mX) :=
      congrArg (fun x => (nativeIdealLineMultiplication H P).app V x) hg'
    _ = aX • sX :=
      actual_native_ideal_line_mul_pure H P V (actualNativePullSection p T U s) mX
    _ = p.app U aK • sX :=
      congrArg (fun x : Γ(X,V) => x • sX) hι'.symm
    _ = actualNativePullSection p T U (aK • s) :=
      (actualNativePullSection_mul p T U aK s).symm
    _ = actualNativePullSection p T U
          ((nativeIdealLineMultiplication K T).app U (pureSection T K.sheaf U s mK)) :=
      congrArg (actualNativePullSection p T U)
        (actual_native_ideal_line_mul_pure K T U s mK).symm
    _ = _ := congrArg (fun x => actualNativePullSection p T U
        ((nativeIdealLineMultiplication K T).app U x)) he'.symm

theorem actual_native_weighted_line_image_with_inclusion
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules)
    (H : X.IdealSheafData) (K : Y.IdealSheafData) (L : X.Modules)
    (hT : HasNativeCofinalFrames T)
    (eL : L ≅ siteTensor ((pullback p).obj T) H.sheaf)
    (eH : (pushforward p).obj H.sheaf ≅ K.sheaf)
    (hH : eH.hom ≫ K.sheafι ≫ nativeStructureDirectImage p =
      (pushforward p).map H.sheafι) :
    ∃ eD : (pushforward p).obj L ≅ siteTensor T K.sheaf,
      (pushforward p).map (eL.hom ≫ nativeIdealLineMultiplication H ((pullback p).obj T)) =
        eD.hom ≫ nativeIdealLineMultiplication K T ≫ (pullbackPushforwardAdjunction p).unit.app T := by
  let g := nativeProjectionFormulaArrow p T H.sheaf
  let _ : IsIso g := actual_native_projection_formula_isIso p T H.sheaf hT
  let e : siteTensor T ((pushforward p).obj H.sheaf) ≅ siteTensor T K.sheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := T) eH
  let E : (pushforward p).obj L ≅ siteTensor T K.sheaf :=
    (pushforward p).mapIso eL ≪≫ (asIso g).symm ≪≫ e
  let μ := (pushforward p).map (nativeIdealLineMultiplication H ((pullback p).obj T))
  let ν := nativeIdealLineMultiplication K T ≫ (pullbackPushforwardAdjunction p).unit.app T
  have h : g ≫ μ = e.hom ≫ ν :=
    actual_native_weighted_projection_inclusion_square p T H K eH hH
  have hh : (asIso g).inv ≫ e.hom ≫ ν = μ := by
    rw [← h,← Category.assoc]
    exact (congrArg (fun q => q ≫ μ) (asIso g).inv_hom_id).trans (Category.id_comp _)
  refine ⟨E,?_⟩
  change (pushforward p).map (eL.hom ≫ nativeIdealLineMultiplication H ((pullback p).obj T)) =
    (((pushforward p).map eL.hom ≫ (asIso g).inv) ≫ e.hom) ≫ ν
  rw [Functor.map_comp,Category.assoc,Category.assoc,hh]

end
end BiranII.NativeWeightedLineImageInclusion
