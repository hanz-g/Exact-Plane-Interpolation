import BiranIINativeLineEndomorphismTopScalar
import BiranIINativeIsoGroundGlobalSections

/-! On an actual line with only base-field global structure sections,
any two actual line isomorphisms transport a subspace of native Γ
to exactly the same image. No abstract GL normalisation is allowed. -/
namespace BiranII.NativeLineIsoImageIndependent
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeLineEndomorphismTopScalar BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_line_iso_image_le
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (hConst : Function.Surjective (baseRingToGlobalSections k X))
    {A M : X.Modules} (hM : HasNativeCofinalFrames M)
    (e f : A ≅ M) (S : Submodule k Γ(A,⊤)) :
    S.map (nativeActualModuleIsoGroundSections k f).toLinearMap ≤
      S.map (nativeActualModuleIsoGroundSections k e).toLinearMap := by
  let q := e.symm ≪≫ f
  obtain ⟨c,hc⟩ := actual_native_line_endomorphism_top_scalar M hM q.hom
  obtain ⟨r,hr⟩ := hConst c
  let eΓ := nativeActualModuleIsoGroundSections k e
  let fΓ := nativeActualModuleIsoGroundSections k f
  have hComp : e.hom ≫ q.hom = f.hom := by simp [q]
  have heq (x : Γ(A,⊤)) : fΓ x = r • eΓ x := by
    have h := congrArg (fun z : A ⟶ M => z.app ⊤ x) hComp
    change q.hom.app ⊤ (e.hom.app ⊤ x) = f.hom.app ⊤ x at h
    change f.hom.app ⊤ x = r • e.hom.app ⊤ x
    refine h.symm.trans ((hc (e.hom.app ⊤ x)).trans ?_)
    rw [base_smul_globalSections,hr]
  intro z hz
  obtain ⟨x,hx,hz⟩ := Submodule.mem_map.mp hz
  change fΓ x = z at hz
  rw [← hz,heq]
  exact Submodule.smul_mem _ r (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem actual_native_line_iso_image_independent
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (hConst : Function.Surjective (baseRingToGlobalSections k X))
    {A M : X.Modules} (hM : HasNativeCofinalFrames M)
    (e f : A ≅ M) (S : Submodule k Γ(A,⊤)) :
    S.map (nativeActualModuleIsoGroundSections k e).toLinearMap =
      S.map (nativeActualModuleIsoGroundSections k f).toLinearMap :=
  le_antisymm (actual_native_line_iso_image_le k hConst hM f e S)
    (actual_native_line_iso_image_le k hConst hM e f S)

end
end BiranII.NativeLineIsoImageIndependent
