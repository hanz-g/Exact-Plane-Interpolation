import BiranIINativeLineIsoImageIndependent
import BiranIINativeAttachingStructureConstants
import BiranIINativeSelectedAttachingTargetFinrank

/-! Independence of the actual attaching trace image from a chosen
line trivialization, in the SAME canonical P¹ target and ground.
This removes the genuine remaining scalar ambiguity; different
native sheaf isomorphisms cannot create arbitrary binary motion. -/
namespace BiranII.NativeAttachingLineImageIndependent
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingStructureConstants
open BiranII.NativeIsoGroundGlobalSections BiranII.NativeLineIsoImageIndependent
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "G" => (attachingGrading k)

theorem actual_native_attaching_line_image_independent
    {R : Scheme.{u}} (rR : R ⟶ Spec (CommRingCat.of k))
    (eR : R ≅ Proj G) (hR : eR.hom ≫ Proj.toSpecCoeff (R := k) G = rR)
    (d : ℕ) (M : R.Modules)
    (e f : M ≅ (pullback eR.hom).obj (Proj.twistingSheaf G (d : ℤ))) :
    let _ : R.Over (Spec (CommRingCat.of k)) := ⟨rR⟩
    let _ : (Proj G).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
    let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
    let T := Proj.twistingSheaf G (d : ℤ)
    let eΓ := (nativeActualModuleIsoGroundSections k e).trans
      (nativeActualIsoPullbackGroundSections k eR T).symm
    let fΓ := (nativeActualModuleIsoGroundSections k f).trans
      (nativeActualIsoPullbackGroundSections k eR T).symm
    ∀ S : Submodule k Γ(M,⊤), S.map eΓ.toLinearMap = S.map fΓ.toLinearMap := by
  intro overR overP overE T eΓ fΓ S
  let _ : R.Over (Spec (CommRingCat.of k)) := overR
  let _ : (Proj G).Over (Spec (CommRingCat.of k)) := overP
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := overE
  have hConst : Function.Surjective (baseRingToGlobalSections k R) := by
    intro z
    let y : Γ(Proj G,⊤) := eR.inv.appTop z
    have he : eR.inv.appTop ≫ eR.hom.appTop = 𝟙 _ :=
      (Scheme.Hom.comp_appTop eR.hom eR.inv).symm.trans
        ((congrArg Scheme.Hom.appTop eR.hom_inv_id).trans Scheme.Hom.id_appTop)
    have hy : eR.hom.appTop y = z := ConcreteCategory.congr_hom he z
    obtain ⟨c,hc⟩ := (actual_native_attaching_structure_constants k) y
    refine ⟨c,?_⟩
    change rR.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) = z
    have hc' : (Proj.toSpecCoeff (R := k) G).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) = y := hc
    rw [← hR,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply]
    exact (congrArg eR.hom.appTop hc').trans hy
  let xs : AttachingLabels → MvPolynomial AttachingLabels k := MvPolynomial.X
  have hxs (a : AttachingLabels) : xs a ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCov : (⨆ a, Proj.basicOpen G (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G xs (MvPolynomial.irrelevant_eq_span_X AttachingLabels k).le
  have hT : HasNativeCofinalFrames T := proj_hasNativeCofinalFrames xs hxs hCov (d : ℤ)
  have hM : HasNativeCofinalFrames ((pullback eR.hom).obj T) :=
    pullback_hasNativeCofinalFrames eR.hom T hT
  have h := actual_native_line_iso_image_independent k hConst hM e f S
  let u := (nativeActualIsoPullbackGroundSections k eR T).symm
  change S.map (u.toLinearMap.comp (nativeActualModuleIsoGroundSections k e).toLinearMap) =
    S.map (u.toLinearMap.comp (nativeActualModuleIsoGroundSections k f).toLinearMap)
  rw [Submodule.map_comp,Submodule.map_comp,h]

end
end BiranII.NativeAttachingLineImageIndependent
