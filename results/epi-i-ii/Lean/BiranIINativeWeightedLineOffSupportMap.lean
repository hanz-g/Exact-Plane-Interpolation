import BiranIINativeClosedIdealLineAffineExact
import BiranIINativeProjectionFormulaFramed

/-! The original weighted-to-unweighted line multiplication itself
becomes an isomorphism away from the actual support of its ideal.
Thus its pullback to the actual attaching seam is a canonical
trivialization, not an arbitrary iso of lines. -/
namespace BiranII.NativeWeightedLineOffSupportMap
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open BiranII.NativeIdealLineMultiplication BiranII.NativeProjectionPureFrame BiranII.NativeSubopenFrameIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_weighted_line_mul_app_isIso_off_support
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)
    (U : X.Opens) (hU : U ≤ I.support.compl)
    (e : O U.toScheme ≅ M.restrict U.ι) :
    IsIso ((nativeIdealLineMultiplication I M).app U) := by
  let s := ambientCompatibleFrameSection M U e
  let a : Γ(X,U) → Γ(M,U) := fun r => r • s
  let b : Γ(I.sheaf,U) → Γ(siteTensor M I.sheaf,U) :=
    fun z => pureSection M I.sheaf U s z
  let j : Γ(I.sheaf,U) → Γ(X,U) := I.sheafι.app U
  let μ := (nativeIdealLineMultiplication I M).app U
  have ha : Function.Bijective a := native_frame_top_bijective M U e
  have hb : Function.Bijective b := actual_native_pure_frame_section_bijective U M I.sheaf e
  have htop : I.sections U = ⊤ :=
    (Ideal.eq_top_iff_one (I.sections U)).mpr ((I.one_mem_sections_iff_le_support_compl U).mpr hU)
  have hj : Function.Bijective j := by
    refine ⟨I.sheafι_app_injective U,?_⟩
    intro r
    have hr : r ∈ I.sections U := htop.symm ▸ (Submodule.mem_top : r ∈ (⊤ : Ideal Γ(X,U)))
    exact ⟨I.sectionMk r hr,I.sheafι_app_sectionMk r hr⟩
  have hm (z : Γ(I.sheaf,U)) : μ (b z) = a (j z) :=
    actual_native_ideal_line_mul_pure I M U s z
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective μ
  constructor
  · intro x y hxy
    obtain ⟨z,rfl⟩ := hb.surjective x
    obtain ⟨v,rfl⟩ := hb.surjective y
    exact congrArg b (hj.injective (ha.injective
      ((hm z).symm.trans (hxy.trans (hm v)))))
  · intro x
    obtain ⟨r,hr⟩ := ha.surjective x
    obtain ⟨z,hz⟩ := hj.surjective r
    exact ⟨b z,(hm z).trans ((congrArg a hz).trans hr)⟩

theorem actual_native_weighted_line_mul_restrict_isIso_off_support
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)
    (hM : HasNativeCofinalFrames M)
    (W : X.Opens) (hW : W ≤ I.support.compl) :
    IsIso ((restrictFunctor W.ι).map (nativeIdealLineMultiplication I M)) := by
  let j := W.ι
  let A := siteTensor M I.sheaf
  let μ := nativeIdealLineMultiplication I M
  let f := (restrictFunctor j).map μ
  let Z := {V : W.toScheme.Opens // Nonempty (O (j ''ᵁ V).toScheme ≅ M.restrict (j ''ᵁ V).ι)}
  let B : Z → W.toScheme.Opens := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    have hx' : j x ∈ j ''ᵁ V := ⟨x,hx,rfl⟩
    obtain ⟨T,hT,hxT,he⟩ := hM (j ''ᵁ V) (j x) hx'
    let Q := j ⁻¹ᵁ T
    have hQ : Q ≤ V := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := hT hy
      have heq : z = y := Subtype.val_injective hzy
      exact heq ▸ hz
    have hQT : j ''ᵁ Q = T := by
      apply le_antisymm (j.image_preimage_le T)
      intro y hy
      obtain ⟨z,_hz,rfl⟩ := hT hy
      exact ⟨z,hy,rfl⟩
    have he' : Nonempty (O (j ''ᵁ Q).toScheme ≅ M.restrict (j ''ᵁ Q).ι) := by
      rw [hQT]
      exact he
    exact ⟨Q,⟨⟨Q,he'⟩,rfl⟩,hxT,hQ⟩
  have hIso (z : Z) : IsIso (f.app (B z)) := by
    let V := z.val
    let T := j ''ᵁ V
    have hT : T ≤ I.support.compl := by
      rintro _ ⟨x,_hx,rfl⟩
      exact hW x.property
    obtain ⟨e⟩ := z.property
    let _ : IsIso (μ.app T) :=
      actual_native_weighted_line_mul_app_isIso_off_support I M T hT e
    let eA := A.restrictAppIso j V
    let eM := M.restrictAppIso j V
    have he : f.app V ≫ eM.hom = eA.hom ≫ μ.app T := rfl
    have hf : f.app V = eA.hom ≫ μ.app T ≫ eM.inv := by
      apply (cancel_mono eM.hom).mp
      rw [he]
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change IsIso (f.app V)
    rw [hf]
    infer_instance
  let ψ : (⟨(A.restrict j).presheaf,(A.restrict j).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat.{u} W.toScheme) ⟶
      ⟨(M.restrict j).presheaf,(M.restrict j).isSheaf⟩ := ObjectProperty.homMk f.mapPresheaf
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB hIso
  have : IsIso ((TopCat.Sheaf.forget _ _).map ψ) := Functor.map_isIso _ _
  exact Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U =>
    NatIso.isIso_app_of_isIso ((TopCat.Sheaf.forget _ _).map ψ) (op U)

theorem actual_native_weighted_line_mul_pullback_isIso_off_support
    {X Y : Scheme.{u}} (I : Y.IdealSheafData) (M : Y.Modules)
    (hM : HasNativeCofinalFrames M) (f : X ⟶ Y)
    (hI : I.comap f = ⊤) :
    IsIso ((pullback f).map (nativeIdealLineMultiplication I M)) := by
  let W : Y.Opens := I.support.compl
  have hf : f ⁻¹ᵁ W = ⊤ := (Scheme.IdealSheafData.comap_eq_top_iff I f).mp hI
  have hRange : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hf.ge (Opens.mem_top x)
  let q : X ⟶ W.toScheme := IsOpenImmersion.lift W.ι f hRange
  have hq : q ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  let μ := nativeIdealLineMultiplication I M
  have hW : IsIso ((restrictFunctor W.ι).map μ) :=
    actual_native_weighted_line_mul_restrict_isIso_off_support I M hM W le_rfl
  let _ : IsIso ((pullback W.ι).map μ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback W.ι) μ).mp hW
  have hComp : IsIso (((pullback W.ι) ⋙ (pullback q)).map μ) := by
    change IsIso ((pullback q).map ((pullback W.ι).map μ))
    infer_instance
  rw [← hq]
  exact (NatIso.isIso_map_iff (pullbackComp q W.ι) μ).mp hComp

end
end BiranII.NativeWeightedLineOffSupportMap
