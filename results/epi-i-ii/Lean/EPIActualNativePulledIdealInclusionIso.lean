import EPIActualNativePulledIdealGeneratorFrameBasis
import EPIActualNativeFrameCoefficient
import EPIActualNativeFramedIsoDescent
import EPIActualSmallerOpenPullbackFrame

/-! The inclusion of two regular-principal ideals which coincide near
the actual image is an isomorphism after arbitrary native pullback.
The target is the pulled ideal module, not the image ideal. -/
noncomputable section
namespace EPI.ActualNativePulledIdealInclusionIso
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeFrameCoefficient EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualSmallerOpenPullbackFrame EPI.ActualNativeAdjointFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_ideal_inclusion_preserves_same_generator_frame
    {Y : Scheme.{u}} (I J : Y.IdealSheafData) (h : I ≤ J)
    (U : Y.affineOpens) (a : Γ(Y,U.val)) (ha : IsSMulRegular Γ(Y,U.val) a)
    (hI : I.ideal U = Ideal.span (Set.singleton a))
    (hJ : J.ideal U = Ideal.span (Set.singleton a)) :
    (generatorOpenIso I U a ha hI U.val le_rfl).hom ≫
      (restrictFunctor U.val.ι).map (I.sheafHomOfLE h) =
      (generatorOpenIso J U a ha hJ U.val le_rfl).hom := by
  let k : I.sheaf ⟶ J.sheaf := I.sheafHomOfLE h
  let eI := generatorOpenIso I U a ha hI U.val le_rfl
  let eJ := generatorOpenIso J U a ha hJ U.val le_rfl
  let s := generatorSection I U a hI
  let t := generatorSection J U a hJ
  have ht : k.app U.val s = t := by
    apply J.sheafι_app_injective U.val
    exact (I.sheafι_app_sheafHomOfLE_app h U.val s).trans
      ((I.sheafι_app_sectionMk a _).trans (J.sheafι_app_sectionMk a _).symm)
  have hI' : eI.hom = frameHom I.sheaf U.val s :=
    (ambientCompatibleFrameSection_hom I.sheaf U.val eI).symm.trans
      (congrArg (frameHom I.sheaf U.val)
        (actual_native_generatorOpenIso_ambient_section_eq I U a ha hI))
  have hJ' : eJ.hom = frameHom J.sheaf U.val t :=
    (ambientCompatibleFrameSection_hom J.sheaf U.val eJ).symm.trans
      (congrArg (frameHom J.sheaf U.val)
        (actual_native_generatorOpenIso_ambient_section_eq J U a ha hJ))
  change eI.hom ≫ (restrictFunctor U.val.ι).map k = eJ.hom
  exact (congrArg (fun b => b ≫ (restrictFunctor U.val.ι).map k) hI').trans
    ((frameHom_comp_native_restrict_map k U.val s).trans
      ((congrArg (frameHom J.sheaf U.val) ht).trans hJ'.symm))

theorem actual_native_pulled_ideal_inclusion_isIso_of_same_regular_generator_at_image
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) (h : I ≤ J)
    (hLocal : ∀ x : X, ∃ U : Y.affineOpens, f x ∈ U.val ∧
      ∃ a : Γ(Y,U.val), IsSMulRegular Γ(Y,U.val) a ∧
        I.ideal U = Ideal.span (Set.singleton a) ∧
        J.ideal U = Ideal.span (Set.singleton a)) :
    IsIso ((pullback f).map (I.sheafHomOfLE h)) := by
  let k : I.sheaf ⟶ J.sheaf := I.sheafHomOfLE h
  apply actual_native_isIso_of_cofinal_framed_restrictions
  intro T x
  obtain ⟨U,hU,a,ha,hI,hJ⟩ := hLocal x.val
  let V := T ⊓ f ⁻¹ᵁ U.val
  have hV : V ≤ f ⁻¹ᵁ U.val := inf_le_right
  let eI := generatorOpenIso I U a ha hI U.val le_rfl
  let eJ := generatorOpenIso J U a ha hJ U.val le_rfl
  let kU := (restrictFunctor U.val.ι).map k
  have hEq : eI.hom ≫ kU = eJ.hom :=
    actual_ideal_inclusion_preserves_same_generator_frame I J h U a ha hI hJ
  let _ : IsIso (eI.hom ≫ kU) := hEq.symm ▸ (Iso.isIso_hom eJ)
  let _ : IsIso kU := IsIso.of_isIso_comp_left eI.hom kU
  let C := actualSmallerOpenPullbackComparison f U.val V hV
  let P := pullback (f.resLE U.val V hV)
  let R := restrictFunctor V.ι
  let L := pullback f
  have hNat : P.map kU ≫ C.hom.app J.sheaf =
      C.hom.app I.sheaf ≫ R.map (L.map k) := C.hom.naturality k
  have he : (C.app I.sheaf).inv ≫ (P.map kU ≫ C.hom.app J.sheaf) =
      R.map (L.map k) := (Iso.inv_comp_eq (C.app I.sheaf)).mpr hNat
  let hk : IsIso (R.map (L.map k)) :=
    he ▸ (inferInstanceAs (IsIso ((C.app I.sheaf).inv ≫ (P.map kU ≫ C.hom.app J.sheaf))))
  exact ⟨V,homOfLE inf_le_left,⟨x.property,(Scheme.Hom.mem_preimage f).mpr hU⟩,hk,
    ⟨actualSmallerOpenPullbackFrame f U.val V hV J.sheaf eJ⟩⟩

end EPI.ActualNativePulledIdealInclusionIso
