import BiranIINativeOpenGroundSectionsIso
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
/-! The literal generic open in the actual formal branch is the base change
of the original family along the actual fraction-field arrow. Its native
line sections carry exactly the scalar of that same fraction field. -/
namespace BiranII.NativeFormalGenericGroundSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.NativeOpenGroundSectionsIso BiranII.NativeIsoGroundGlobalSections
open EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "L" => (FractionRing A)
local notation "g" => (Spec.map (CommRingCat.ofHom (algebraMap A L)))
theorem actual_native_formal_generic_cartesian
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of A) ⟶ E)
    (U : (CategoryTheory.Limits.pullback p l).Opens)
    (q : U.toScheme ⟶ Spec (CommRingCat.of L))
    (Hq : IsPullback q U.ι g (pullback.snd p l)) :
    IsPullback (U.ι ≫ pullback.fst p l) q p (g ≫ l) := by
  exact (Hq.paste_vert (IsPullback.of_hasPullback p l).flip).flip

theorem actual_native_formal_generic_ground_sections
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of A) ⟶ E)
    (U : (CategoryTheory.Limits.pullback p l).Opens)
    (q : U.toScheme ⟶ Spec (CommRingCat.of L))
    (Hq : IsPullback q U.ι g (pullback.snd p l)) (M : G.Modules) :
    let Yη := CategoryTheory.Limits.pullback p (g ≫ l)
    let jη := pullback.fst p (g ≫ l)
    let rη := pullback.snd p (g ≫ l)
    let N := (Scheme.Modules.pullback (pullback.fst p l)).obj M
    let _ : Yη.Over (Spec (CommRingCat.of L)) := ⟨rη⟩
    let _ : Module L Γ(N,U) := Module.compHom Γ(N,U) (U.topIso.hom.hom.comp (coefficient q))
    Nonempty (Γ((Scheme.Modules.pullback jη).obj M,⊤) ≃ₗ[L] Γ(N,U)) := by
  intro Yη jη rη N overY moduleU
  let _ : Yη.Over (Spec (CommRingCat.of L)) := overY
  let _ : U.toScheme.Over (Spec (CommRingCat.of L)) := ⟨q⟩
  let _ : Module L Γ(N,U) := moduleU
  let H := actual_native_formal_generic_cartesian k p l U q Hq
  let e : U.toScheme ≅ Yη := H.isoPullback
  have hj : e.hom ≫ jη = U.ι ≫ pullback.fst p l := H.isoPullback_hom_fst
  have hr : e.hom ≫ rη = q := H.isoPullback_hom_snd
  let _ : e.hom.IsOver (Spec (CommRingCat.of L)) := ⟨hr⟩
  let e₁ := (pullbackComp e.hom jη).app M
  let e₂ := eqToIso (congrArg (fun a : U.toScheme ⟶ G => (Scheme.Modules.pullback a).obj M) hj)
  let e₃ := ((pullbackComp U.ι (pullback.fst p l)).app M).symm
  let eM : (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback jη).obj M) ≅
      (Scheme.Modules.pullback U.ι).obj N := e₁ ≪≫ e₂ ≪≫ e₃
  obtain ⟨eTop⟩ := actual_native_open_ground_sections_iso L U q N
  exact ⟨(nativeActualIsoPullbackGroundSections L e ((Scheme.Modules.pullback jη).obj M)).trans
    ((nativeActualModuleIsoGroundSections L eM).trans eTop)⟩
end
end BiranII.NativeFormalGenericGroundSections
