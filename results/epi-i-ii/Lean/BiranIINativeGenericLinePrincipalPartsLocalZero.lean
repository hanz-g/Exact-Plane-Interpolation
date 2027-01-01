import BiranIINativeGenericPointLineResolution
import BiranIINativeIntegralAffineQuotient
import BiranIINativeCofinalSiteTensorFrame
import Mathlib.Topology.Sheaves.Stalks

/-! On the actual integral scheme, a rational scalar on the genuine
generic-point direct image is a regular section after shrinking around
the same generic point. For the genuine cofinally framed line's
generic-point resolution, every section of its actual principal-parts
cokernel vanishes on a neighborhood of that generic point. This is the
local support theorem needed for the retained projective seam. -/
namespace BiranII.NativeGenericLinePrincipalPartsLocalZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativePullbackSections EPI.ActualPullbackOpenFrame
open EPI.ActualNativePulledFrameUnit EPI.ActualOpenDualFrame
open BiranII.NativeGenericPointModule BiranII.NativeGenericPointLineResolution
open BiranII.NativeCofinalSiteTensorFrame BiranII.NativeIntegralAffineQuotient
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_generic_coefficient_eventual_lift
    (X : Scheme.{u}) [IsIntegral X] (U : X.Opens)
    (hη : genericPoint X ∈ U)
    (r : Γ(Spec X.functionField,(nativeGenericPointArrow X) ⁻¹ᵁ U)) :
    ∃ V : X.Opens, ∃ hVU : V ≤ U, genericPoint X ∈ V ∧
      ∃ c : Γ(X,V), (nativeGenericPointArrow X).app V c =
        (Spec X.functionField).presheaf.map
          ((Opens.map (nativeGenericPointArrow X).base).map (homOfLE hVU)).op r := by
  let j := nativeGenericPointArrow X
  let Z := Spec X.functionField
  let _ : Nonempty U := ⟨⟨genericPoint X,hη⟩⟩
  let a : (j ⁻¹ᵁ U) ⟶ (⊤ : Z.Opens) := homOfLE le_top
  have ha : a = eqToHom (actual_native_generic_preimage_top X U) := Subsingleton.elim _ _
  let _ : IsIso a := by rw [ha]; infer_instance
  let eU : X.functionField ⟶ Γ(Z,j ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso X.functionField).inv ≫ Z.presheaf.map a.op
  let _ : IsIso eU := by dsimp only [eU]; infer_instance
  obtain ⟨r₀,hr⟩ := (ConcreteCategory.bijective_of_isIso eU).surjective r
  obtain ⟨V,hVU,hηV,c,hc⟩ := X.presheaf.exists_le_germ_eq r₀ hη
  let b : (j ⁻¹ᵁ V) ⟶ (j ⁻¹ᵁ U) := (Opens.map j.base).map (homOfLE hVU)
  let aV : (j ⁻¹ᵁ V) ⟶ (⊤ : Z.Opens) := homOfLE le_top
  have hab : b ≫ a = aV := Subsingleton.elim _ _
  let eV : X.functionField ⟶ Γ(Z,j ⁻¹ᵁ V) :=
    (Scheme.ΓSpecIso X.functionField).inv ≫ Z.presheaf.map aV.op
  have he : eV = eU ≫ Z.presheaf.map b.op := by
    dsimp only [eV,eU]
    rw [← hab,op_comp,Functor.map_comp,Category.assoc]
  have hj : j.app V = X.presheaf.germ V (genericPoint X) hηV ≫ eV :=
    Scheme.fromSpecStalk_app hηV
  refine ⟨V,hVU,hηV,c,?_⟩
  change j.app V c = Z.presheaf.map b.op r
  rw [hj,ConcreteCategory.comp_apply,hc,he,ConcreteCategory.comp_apply,hr]

theorem actual_native_generic_line_principal_parts_zero_near_generic
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (U : X.Opens) (hη : genericPoint X ∈ U)
    (s : Γ((nativeGenericLineResolutionRow M).X₃,U)) :
    ∃ V : X.Opens, ∃ hVU : V ≤ U, genericPoint X ∈ V ∧
      (nativeGenericLineResolutionRow M).X₃.presheaf.map (homOfLE hVU).op s = 0 := by
  let S := nativeGenericLineResolutionRow M
  have hS : S.ShortExact := actual_native_generic_line_resolution_shortExact M hM
  let _ : Mono S.f := hS.mono_f
  let _ : Epi S.g := hS.epi_g
  obtain ⟨A,hAU,hηA,⟨e⟩⟩ :=
    actual_affine_cofinal_native_frames M hM U (genericPoint X) hη
  let V := A.val
  let a : V ⟶ U := homOfLE hAU
  let t := S.X₃.presheaf.map a.op s
  obtain ⟨y,hy⟩ := native_framed_affine_quotient_lifts_on_integral S hS.exact V A.property e t
  let j := nativeGenericPointArrow X
  let P := (Scheme.Modules.pullback j).obj M
  let z := ambientCompatibleFrameSection M V e
  have hB : Function.Bijective
      (fun r : Γ(Spec X.functionField,j ⁻¹ᵁ V) =>
        r • actualNativePullSection j M V z) := by
    have h := BiranII.NativeSubopenFrameIso.native_frame_top_bijective P (j ⁻¹ᵁ V) (pullbackOpenFrame j V M e)
    rw [actual_pullback_open_frame_ambient_section j V M e] at h
    exact h
  obtain ⟨r,hr⟩ := hB.surjective y
  obtain ⟨W,hWV,hηW,c,hc⟩ := actual_native_generic_coefficient_eventual_lift X V hηA r
  let b : W ⟶ V := homOfLE hWV
  let bj := (Opens.map j.base).map b
  let zW := M.presheaf.map b.op z
  have hMid : S.X₂.presheaf.map b.op y = S.f.app W (c • zW) := by
    change P.presheaf.map bj.op y = actualNativePullSection j M W (c • zW)
    calc
      P.presheaf.map bj.op y = P.presheaf.map bj.op (r • actualNativePullSection j M V z) :=
        congrArg _ hr.symm
      _ = (Spec X.functionField).presheaf.map bj.op r •
          P.presheaf.map bj.op (actualNativePullSection j M V z) :=
        Scheme.Modules.map_smul P bj r (actualNativePullSection j M V z)
      _ = j.app W c • actualNativePullSection j M W zW :=
        congrArg₂ (fun (a : Γ(Spec X.functionField,j ⁻¹ᵁ W)) (t : Γ(P,j ⁻¹ᵁ W)) => a • t)
          hc.symm (actualNativePullSection_restrict j M b z).symm
      _ = actualNativePullSection j M W (c • zW) :=
        (actualNativePullSection_mul j M W c zW).symm
  let d : W ⟶ U := homOfLE (hWV.trans hAU)
  have hba : b ≫ a = d := Subsingleton.elim _ _
  have hsW : S.X₃.presheaf.map d.op s = S.X₃.presheaf.map b.op t := by
    dsimp only [t]
    rw [← hba,op_comp,S.X₃.presheaf.map_comp_apply]
  have hn : S.g.app W (S.X₂.presheaf.map b.op y) =
      S.X₃.presheaf.map b.op (S.g.app V y) :=
    ConcreteCategory.congr_hom (S.g.mapPresheaf.naturality b.op) y
  have hZero : S.g.app W (S.f.app W (c • zW)) = 0 := by
    let x : Γ(S.X₁,W) := c • zW
    have h := congrArg (fun m : S.X₁ ⟶ S.X₃ => m.app W x) S.zero
    calc
      S.g.app W (S.f.app W x) = (S.f ≫ S.g).app W x := rfl
      _ = (0 : S.X₁ ⟶ S.X₃).app W x := h
      _ = 0 := rfl
  refine ⟨W,hWV.trans hAU,hηW,?_⟩
  change S.X₃.presheaf.map d.op s = 0
  calc
    S.X₃.presheaf.map d.op s = S.X₃.presheaf.map b.op t := hsW
    _ = S.X₃.presheaf.map b.op (S.g.app V y) := congrArg _ hy.symm
    _ = S.g.app W (S.X₂.presheaf.map b.op y) := hn.symm
    _ = 0 := (congrArg _ hMid).trans hZero

end
end BiranII.NativeGenericLinePrincipalPartsLocalZero
