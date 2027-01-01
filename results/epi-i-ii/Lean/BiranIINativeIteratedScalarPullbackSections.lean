import BiranIINativeIsoGroundGlobalSections
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual iterated base change and direct base change of the same
ambient native line have the same ground sections. Both scheme
projections are preserved by the exact pasted Cartesian comparison. -/
namespace BiranII.NativeIteratedScalarPullbackSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
theorem actual_native_iterated_scalar_pullback_sections
    {X Y S : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ S)
    (a : Spec (CommRingCat.of k) ⟶ S) (M : X.Modules) :
    let _T := CategoryTheory.Limits.pullback q a
    let f := pullback.fst q a
    let F := CategoryTheory.Limits.pullback p f
    let j := pullback.fst p f
    let rF := pullback.snd p f ≫ pullback.snd q a
    let G := CategoryTheory.Limits.pullback (p ≫ q) a
    let jG := pullback.fst (p ≫ q) a
    let rG := pullback.snd (p ≫ q) a
    let _ : F.Over (Spec (CommRingCat.of k)) := ⟨rF⟩
    let _ : G.Over (Spec (CommRingCat.of k)) := ⟨rG⟩
    ∃ e : F ≅ G, e.hom ≫ jG = j ∧ e.hom ≫ rG = rF ∧
      Nonempty (Γ((Scheme.Modules.pullback jG).obj M,⊤) ≃ₗ[k]
        Γ((Scheme.Modules.pullback j).obj M,⊤)) := by
  intro T f F j rF G jG rG overF overG
  let _ : F.Over (Spec (CommRingCat.of k)) := overF
  let _ : G.Over (Spec (CommRingCat.of k)) := overG
  have H : IsPullback j rF (p ≫ q) a :=
    (IsPullback.of_hasPullback p f).paste_vert (IsPullback.of_hasPullback q a)
  let e : F ≅ G := H.isoPullback
  have hJ : e.hom ≫ jG = j := H.isoPullback_hom_fst
  have hR : e.hom ≫ rG = rF := H.isoPullback_hom_snd
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
  let e₀ := nativeActualIsoPullbackGroundSections k e ((Scheme.Modules.pullback jG).obj M)
  let C := (pullbackComp e.hom jG).app M ≪≫ (pullbackCongr hJ).app M
  let e₁ := nativeActualModuleIsoGroundSections k C
  exact ⟨e,hJ,hR,⟨e₀.trans e₁⟩⟩
end
end BiranII.NativeIteratedScalarPullbackSections
