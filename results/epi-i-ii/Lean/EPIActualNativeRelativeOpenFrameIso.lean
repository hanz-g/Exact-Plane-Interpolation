import EPIActualNativeRelativeFrameGluing
import EPIActualNativeFrameScalarCoverDetection

/-! For every actual open U, native unit frames on a genuine cover
glue to a single native unit frame exactly when the local generators
agree. The pair agreement need only be checked on a cover of each
actual physical intersection. -/
noncomputable section
namespace EPI.ActualNativeRelativeFrameGluing
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeSectionSubopenFrame EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
variable {X : Scheme.{u}} (M : X.Modules)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem exists_native_relative_frame_of_compatible_cover
    {ι : Type w} (U : X.Opens) (C : ι → X.Opens) (hU : ∀ i,C i≤U)
    (hC : U≤⨆ i,C i) (e : ∀ i, O (C i).toScheme ≅ M.restrict (C i).ι)
    (hEq : ∀ i j,
      restrictNativeFrame M (homOfLE (inf_le_left : C i⊓C j≤C i)) (e i) =
      restrictNativeFrame M (homOfLE (inf_le_right : C i⊓C j≤C j)) (e j)) :
    ∃ E : O U.toScheme ≅ M.restrict U.ι,
      ∀ i, restrictNativeFrame M (homOfLE (hU i)) E = e i := by
  let s (i : ι) := ambientCompatibleFrameSection M (C i) (e i)
  have hB (i : ι) : BasisOn M (C i) (s i) :=
    ambientCompatibleFrameSection_bijective M (C i) (e i)
  have hs (i j : ι) :
      M.presheaf.map (homOfLE (inf_le_left : C i⊓C j≤C i)).op (s i) =
      M.presheaf.map (homOfLE (inf_le_right : C i⊓C j≤C j)).op (s j) :=
    (actual_over_site_frame_section_restrict M inf_le_left (e i)).symm.trans
      ((congrArg (ambientCompatibleFrameSection M (C i⊓C j)) (hEq i j)).trans
        (actual_over_site_frame_section_restrict M inf_le_right (e j)))
  obtain ⟨t,ht,hT⟩ := exists_native_relative_basis_of_compatible_cover M U C hU hC s hB hs
  let E := frameIso M U t hT
  refine ⟨E,fun i => ?_⟩
  let E' := restrictNativeFrame M (homOfLE (hU i)) E
  have hS : ambientCompatibleFrameSection M (C i) E' = s i :=
    (actual_over_site_frame_section_restrict M (hU i) E).trans
      ((congrArg (M.presheaf.map (homOfLE (hU i)).op).hom (actual_section_frame_ambient_value M U t hT)).trans
        (ht i))
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom M (C i) E').symm.trans
    ((congrArg (frameHom M (C i)) hS).trans
      (ambientCompatibleFrameSection_hom M (C i) (e i)))

theorem actual_native_relative_frames_equal_of_physical_pair_refinements
    (U V : X.Opens) (e₀ : O U.toScheme ≅ M.restrict U.ι)
    (e₁ : O V.toScheme ≅ M.restrict V.ι)
    (h : ∀ x : X, x∈U⊓V →
      ∃ (T : X.Opens) (h₀ : T≤U) (h₁ : T≤V), x∈T ∧
        restrictNativeFrame M (homOfLE h₀) e₀ = restrictNativeFrame M (homOfLE h₁) e₁) :
    restrictNativeFrame M (homOfLE (inf_le_left : U⊓V≤U)) e₀ =
      restrictNativeFrame M (homOfLE (inf_le_right : U⊓V≤V)) e₁ := by
  classical
  let H := U⊓V
  let E₀ := restrictNativeFrame M (homOfLE (inf_le_left : H≤U)) e₀
  let E₁ := restrictNativeFrame M (homOfLE (inf_le_right : H≤V)) e₁
  have hChoice (x : H) :
    ∃ (T : X.Opens) (h₀ : T≤U) (h₁ : T≤V), x.val∈T ∧
        restrictNativeFrame M (homOfLE h₀) e₀ = restrictNativeFrame M (homOfLE h₁) e₁ :=
    h x.val x.property
  choose C h₀ h₁ hx he using hChoice
  let k (x : H) : C x≤H := le_inf (h₀ x) (h₁ x)
  have hCov : H≤⨆ x : H,C x := fun x hx' => Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  have hh (x : H) :
      restrictNativeFrame M (homOfLE (k x)) E₁ =
        restrictNativeFrame M (homOfLE (k x)) E₀ :=
    (actual_over_site_frame_restrict_nested M (k x) inf_le_right e₁).trans
      ((he x).symm.trans (actual_over_site_frame_restrict_nested M (k x) inf_le_left e₀).symm)
  let s₀ := ambientCompatibleFrameSection M H E₀
  let s₁ := ambientCompatibleFrameSection M H E₁
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  let j (x : H) : C x ⟶ H := homOfLE (k x)
  have hLocal (x : H) : M.presheaf.map (j x).op s₁ = M.presheaf.map (j x).op s₀ :=
    (actual_over_site_frame_section_restrict M (k x) E₁).symm.trans
      ((congrArg (ambientCompatibleFrameSection M (C x)) (hh x)).trans
        (actual_over_site_frame_section_restrict M (k x) E₀))
  have hG : s₁ = s₀ := G.eq_of_locally_eq' C H j hCov s₁ s₀ hLocal
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom M H E₀).symm.trans
    ((congrArg (frameHom M H) hG.symm).trans (ambientCompatibleFrameSection_hom M H E₁))

end EPI.ActualNativeRelativeFrameGluing
