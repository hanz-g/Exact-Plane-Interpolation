import EPIActualNativeHomGlobalIsoScalar
import EPIActualNativeLineTensorCancelAmbientCoefficient
import BiranIINativeSubopenFrameIso
import EPIActualNativeAmbientHomFrameValue

/-! A cofinally framed actual native line endomorphism acts by one
actual global structure scalar on its actual top sections. This
is the top-section consequence of the existing genuine global Hom
scalar theorem, not a new Hom or local frame construction. -/
namespace BiranII.NativeLineEndomorphismTopScalar
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeLineHomCancellation EPI.ActualNativeHomGlobalIsoScalar
open BiranII.NativeSubopenFrameIso EPI.ActualNativeAmbientHomCoefficientOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private abbrev O (X : Scheme.{u}) := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_line_endomorphism_framed_scalar
    {X : Scheme.{u}} (M : X.Modules) (m : M ⟶ M) (U : X.Opens)
    (a : O U.toScheme ≅ M.restrict U.ι) (r : Γ(X,U))
    (h : (nativeLinearHomModuleSheaf M M).presheaf.map U.leTop.op
        (nativeGlobalLinearHomSectionsEquiv M M m) =
      r • nativeLinearHomFrameSection M M U a a) :
    ∀ s : Γ(M,U), m.app U s = r • s := by
  let H := nativeLinearHomModuleSheaf M M
  let w : Γ(H,U) := nativeLinearHomFrameSection M M U a a
  let c := ambientNativeHomFrameCoefficient m U a a
  have hActual := actual_native_Hom_restriction_reads_ambient_coefficient M M m U a a
  have hEq : c • w = r • w := hActual.symm.trans h
  let j : U ⟶ U := homOfLE le_rfl
  have hj : j = 𝟙 U := Subsingleton.elim _ _
  have hRes : H.presheaf.map j.op w = w := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (H.presheaf.map_id (op U)) w
  have hcr : c = r := by
    apply (native_linearHom_frame_section_is_basis M M U a a U le_rfl).injective
    change c • H.presheaf.map j.op w = r • H.presheaf.map j.op w
    rw [hRes]
    exact hEq
  let z := ambientCompatibleFrameSection M U a
  have hFrame : m.app U z = r • z :=
    (actual_native_ambient_Hom_frame_value m U a a).trans (congrArg (· • z) hcr)
  intro s
  obtain ⟨q,hq⟩ := (native_frame_top_bijective M U a).surjective s
  change q • z = s at hq
  rw [← hq,m.app_smul,hFrame,smul_smul,smul_smul,mul_comm q r]

theorem actual_native_line_endomorphism_top_scalar
    {X : Scheme.{u}} (M : X.Modules) (hM : HasNativeCofinalFrames M) (m : M ⟶ M) :
    ∃ c : Γ(X,⊤), ∀ s : Γ(M,⊤), m.app ⊤ s = c • s := by
  classical
  obtain ⟨c,hc⟩ := exists_actual_native_Hom_scalar_in_all_aligned_frames M M hM (Iso.refl M) m
  have hLocal (U : X.Opens) (a : O U.toScheme ≅ M.restrict U.ι) (s : Γ(M,U)) :
      m.app U s = X.presheaf.map U.leTop.op c • s := by
    let a' : O U.toScheme ≅ M.restrict U.ι :=
      a ≪≫ (restrictFunctor U.ι).mapIso (Iso.refl M)
    have he : a' = a := by
      apply Iso.ext
      let F : X.Modules ⥤ U.toScheme.Modules := restrictFunctor U.ι
      let b : O U.toScheme ≅ F.obj M := a
      change b.hom ≫ F.map (𝟙 M) = b.hom
      have hf : F.map (𝟙 M) = 𝟙 (F.obj M) := F.map_id M
      exact (congrArg (fun q : F.obj M ⟶ F.obj M => b.hom ≫ q) hf).trans
        (Category.comp_id b.hom)
    let r : Γ(X,U) := X.presheaf.map U.leTop.op c
    have h : (nativeLinearHomModuleSheaf M M).presheaf.map U.leTop.op
        (nativeGlobalLinearHomSectionsEquiv M M m) =
      r • nativeLinearHomFrameSection M M U a a' := hc U a
    have h' : (nativeLinearHomModuleSheaf M M).presheaf.map U.leTop.op
        (nativeGlobalLinearHomSectionsEquiv M M m) =
      r • nativeLinearHomFrameSection M M U a a :=
      h.trans (congrArg (fun b : O U.toScheme ≅ M.restrict U.ι =>
        r • nativeLinearHomFrameSection M M U a b) he)
    exact actual_native_line_endomorphism_framed_scalar M m U a r h' s
  have hCover (x : X) : ∃ U : X.Opens, x ∈ U ∧ Nonempty (O U.toScheme ≅ M.restrict U.ι) := by
    obtain ⟨U,_,hx,ha⟩ := hM ⊤ x (Opens.mem_top x)
    exact ⟨U,hx,ha⟩
  choose C hx frame using hCover
  let j (x : X) : C x ⟶ (⊤ : X.Opens) := homOfLE le_top
  have hCov : (⊤ : X.Opens) ≤ ⨆ x : X, C x :=
    fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  refine ⟨c,fun s => ?_⟩
  refine S.eq_of_locally_eq' C ⊤ j hCov _ _ fun x => ?_
  have hn := ConcreteCategory.congr_hom (m.mapPresheaf.naturality (j x).op) s
  change M.presheaf.map (j x).op (m.app ⊤ s) =
    M.presheaf.map (j x).op (c • s)
  change m.app (C x) (M.presheaf.map (j x).op s) =
    M.presheaf.map (j x).op (m.app ⊤ s) at hn
  calc
    _ = m.app (C x) (M.presheaf.map (j x).op s) := hn.symm
    _ = X.presheaf.map (j x).op c • M.presheaf.map (j x).op s :=
      hLocal (C x) (Classical.choice (frame x)) _
    _ = _ := by rw [Scheme.Modules.map_smul]

end
end BiranII.NativeLineEndomorphismTopScalar
