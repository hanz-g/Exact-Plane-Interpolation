import EPIActualNativeLineTensorCancelIso

/-! Cancellation of an actual common line factor reflects
isomorphisms, not just the dimensions of their Hom modules.
The comparison preserves the frame coefficient on each smaller
actual open, hence its property of being a unit. -/
noncomputable section
namespace EPI.ActualNativeLineHomCancellation
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNativeAdjointFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_siteTensor_common_line_cancel_iso_on_cover_with_trace
    {X : Scheme.{u}} (A B L : X.Modules) {ι : Type u} (C : ι → X.Opens)
    (a : ∀ i, O (C i).toScheme ≅ A.restrict (C i).ι)
    (b : ∀ i, O (C i).toScheme ≅ B.restrict (C i).ι)
    (d : ∀ i, O (C i).toScheme ≅ L.restrict (C i).ι)
    (hC : (⨆ i, C i) = ⊤)
    (z : siteTensor A L ≅ siteTensor B L) :
    ∃ e : A ≅ B,
      ∀ (i : ι) (V : X.Opens) (hV : V ≤ C i) (r : Γ(X,V)),
        (nativeLinearHomModuleSheaf A B).presheaf.map V.leTop.op
          (nativeGlobalLinearHomSectionsEquiv A B e.hom) =
          r • (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE hV).op
            (nativeLinearHomFrameSection A B (C i) (a i) (b i)) ↔
        (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map V.leTop.op
          (nativeGlobalLinearHomSectionsEquiv (siteTensor A L) (siteTensor B L) z.hom) =
          r • (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map (homOfLE hV).op
            (nativeLinearHomFrameSection (siteTensor A L) (siteTensor B L) (C i)
              (actualNativeOpenTensorPairFrame A L (C i) (a i) (d i))
              (actualNativeOpenTensorPairFrame B L (C i) (b i) (d i))) := by
  let TA := siteTensor A L
  let TB := siteTensor B L
  let H := nativeLinearHomModuleSheaf A B
  let T := nativeLinearHomModuleSheaf TA TB
  let e : H ≅ T := actualNativeHomTensorCancellationCoverIso A B L C a b d hC
  let t := nativeGlobalLinearHomSectionsEquiv TA TB z.hom
  let s := e.inv.app ⊤ t
  let m := (nativeGlobalLinearHomSectionsEquiv A B).symm s
  have hm : nativeGlobalLinearHomSectionsEquiv A B m = s := Equiv.apply_symm_apply _ _
  have hTop : e.hom.app ⊤ s = t :=
    congrArg (fun q : T ⟶ T => q.app ⊤ t) e.inv_hom_id
  have hRes (V : X.Opens) : e.hom.app V (H.presheaf.map V.leTop.op s) =
      T.presheaf.map V.leTop.op t :=
    by
    have hNat : e.hom.app V (H.presheaf.map V.leTop.op s) =
        T.presheaf.map V.leTop.op (e.hom.app ⊤ s) :=
      ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality V.leTop.op) s
    exact hNat.trans (congrArg (T.presheaf.map V.leTop.op).hom hTop)
  have hIso : IsIso m := by
    apply actual_native_isIso_of_cofinal_framed_restrictions
    intro W x
    have hx : x.val ∈ ⨆ i, C i := hC.symm ▸ (Opens.mem_top x.val)
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    let V := W ⊓ C i
    have hV : V ≤ C i := inf_le_right
    let k : V ⟶ C i := homOfLE hV
    let ar := restrictNativeFrame A k (a i)
    let br := restrictNativeFrame B k (b i)
    let aT := actualNativeOpenTensorPairFrame A L (C i) (a i) (d i)
    let bt := actualNativeOpenTensorPairFrame B L (C i) (b i) (d i)
    let atr := restrictNativeFrame TA k aT
    let btr := restrictNativeFrame TB k bt
    obtain ⟨r,hr⟩ := (native_linearHom_frame_section_is_basis A B (C i) (a i) (b i) V hV).surjective
      (H.presheaf.map V.leTop.op s)
    have ht : T.presheaf.map V.leTop.op t =
        r • T.presheaf.map k.op (nativeLinearHomFrameSection TA TB (C i) aT bt) :=
      (hRes V).symm.trans
        ((congrArg (e.hom.app V).hom hr.symm).trans
          (actual_native_Hom_tensor_cancellation_cover_value A B L C a b d hC i V hV r))
    have hT := nativeGlobalLinearHomSectionsEquiv_restrict TA TB z.hom V
    change nativeLinearHomModuleSectionsEquiv TA TB V (T.presheaf.map V.leTop.op t) =
      (restrictFunctor V.ι).map z.hom at hT
    rw [ht,native_linearHom_frame_section_restrict] at hT
    have hu : IsUnit r :=
      (actual_native_local_Hom_frame_scalar_isIso_iff TA TB V atr btr r).mp
        (hT.symm ▸ (inferInstance : IsIso ((restrictFunctor V.ι).map z.hom)))
    have hM := nativeGlobalLinearHomSectionsEquiv_restrict A B m V
    rw [hm,← hr,native_linearHom_frame_section_restrict] at hM
    have hI : IsIso ((restrictFunctor V.ι).map m) :=
      hM ▸ (actual_native_local_Hom_frame_scalar_isIso_iff A B V ar br r).mpr hu
    exact ⟨V,homOfLE inf_le_left,⟨x.property,hi⟩,hI,⟨br⟩⟩
  let _ : IsIso m := hIso
  refine ⟨asIso m,?_⟩
  intro i V hV r
  change H.presheaf.map V.leTop.op (nativeGlobalLinearHomSectionsEquiv A B m) = _ ↔
    T.presheaf.map V.leTop.op t = _
  rw [hm]
  have hValue := actual_native_Hom_tensor_cancellation_cover_value A B L C a b d hC i V hV r
  constructor
  · intro hh
    exact (hRes V).symm.trans ((congrArg (e.hom.app V).hom hh).trans hValue)
  · intro hh
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).injective
    exact (hRes V).trans (hh.trans hValue.symm)

theorem actual_native_siteTensor_common_line_cancel_iso_all_frames
    {X : Scheme.{u}} (A B L : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B) (hL : HasNativeCofinalFrames L)
    (z : siteTensor A L ≅ siteTensor B L) :
    ∃ e : A ≅ B,
      ∀ (U : X.Opens) (a : O U.toScheme ≅ A.restrict U.ι)
        (b : O U.toScheme ≅ B.restrict U.ι) (d : O U.toScheme ≅ L.restrict U.ι)
        (V : X.Opens) (hV : V ≤ U) (r : Γ(X,V)),
        (nativeLinearHomModuleSheaf A B).presheaf.map V.leTop.op
          (nativeGlobalLinearHomSectionsEquiv A B e.hom) =
          r • (nativeLinearHomModuleSheaf A B).presheaf.map (homOfLE hV).op
            (nativeLinearHomFrameSection A B U a b) ↔
        (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map V.leTop.op
          (nativeGlobalLinearHomSectionsEquiv (siteTensor A L) (siteTensor B L) z.hom) =
          r • (nativeLinearHomModuleSheaf (siteTensor A L) (siteTensor B L)).presheaf.map (homOfLE hV).op
            (nativeLinearHomFrameSection (siteTensor A L) (siteTensor B L) U
              (actualNativeOpenTensorPairFrame A L U a d)
              (actualNativeOpenTensorPairFrame B L U b d)) := by
  let I := Σ U : X.Opens, (O U.toScheme ≅ A.restrict U.ι) ×
    (O U.toScheme ≅ B.restrict U.ι) × (O U.toScheme ≅ L.restrict U.ι)
  let C : I → X.Opens := Sigma.fst
  let a (i : I) : O (C i).toScheme ≅ A.restrict (C i).ι := i.2.1
  let b (i : I) : O (C i).toScheme ≅ B.restrict (C i).ι := i.2.2.1
  let d (i : I) : O (C i).toScheme ≅ L.restrict (C i).ι := i.2.2.2
  have hC : (⨆ i : I, C i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨U,hU,hxU,⟨e⟩⟩ := hA ⊤ x (Opens.mem_top x)
    obtain ⟨V,hVU,hxV,⟨f⟩⟩ := hB U x hxU
    obtain ⟨W,hWV,hxW,⟨g⟩⟩ := hL V x hxV
    let j : I := ⟨W,restrictNativeFrame A (homOfLE (hWV.trans hVU)) e,
      restrictNativeFrame B (homOfLE hWV) f,g⟩
    exact Opens.mem_iSup.mpr ⟨j,hxW⟩
  obtain ⟨e,he⟩ := actual_native_siteTensor_common_line_cancel_iso_on_cover_with_trace A B L C a b d hC z
  refine ⟨e,?_⟩
  intro U a₀ b₀ d₀ V hV r
  let j : I := ⟨U,a₀,b₀,d₀⟩
  exact he j V hV r

end EPI.ActualNativeLineHomCancellation
