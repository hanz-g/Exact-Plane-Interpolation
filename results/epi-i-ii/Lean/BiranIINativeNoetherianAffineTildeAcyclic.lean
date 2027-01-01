import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
Adapted the three elementary tilde exactness declarations and one
evaluation declaration from TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
(Copyright 2026 The Tau Ceti contributors; Apache 2.0).
Only the local exactness proof is used, avoiding its other dependencies.
Noetherian affine cohomology by an injective module resolution and
the exact official injective-associated-sheaf flasque theorem.
-/
namespace BiranII.NativeNoetherianAffineTildeAcyclic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {R : CommRingCat.{u}}

/-- A mapped associated-sheaf morphism sends the section of an element to the
section of its image. -/
private theorem nativeTildeMapValAppToOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (U : (Spec R).Opens) (m : M) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((tilde.map f).val.app (.op U) (tilde.toOpen M U m) = tilde.toOpen N U (f m)) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app f U) m


/-- The map `M~(U) ⟶ N~(U)` on sections induced by an injective linear map `f : M ⟶ N` is
injective. -/
private theorem nativeTildeMapAppInjective {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f.hom) (U : (Spec R).Opensᵒᵖ) :
    Function.Injective ((tilde.map f).val.app U) := by
  -- A section of `M~` over `U` is a family of elements of the localizations `M_p`, `p ∈ U`, and
  -- `tilde.map f` acts on it pointwise through the localized maps `M_p ⟶ N_p`.
  have hloc (p : PrimeSpectrum R) :
      Function.Injective (StructureSheaf.Localizations.comapFun f.hom p) := by
    intro a b hab
    induction a using LocalizedModule.induction_on with | h a s => ?_
    induction b using LocalizedModule.induction_on with | h b t => ?_
    simp only [StructureSheaf.Localizations.comapFun_mk, LocalizedModule.mk_eq,
      Submonoid.smul_def] at hab ⊢
    obtain ⟨c, hc⟩ := hab
    refine ⟨⟨c.val, c.property⟩, hf ?_⟩
    rw [map_smul, map_smul, map_smul, map_smul]
    exact hc
  intro s t hst
  exact Subtype.ext (funext fun p ↦ hloc p.val (congr_arg (fun x ↦ x.val p) hst))

/-- The functor `M ↦ M~` sends monomorphisms of `R`-modules to monomorphisms of
`𝒪_{Spec R}`-modules. -/
local instance nativeMonoTildeMap {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] : Mono (tilde.map f) :=
  (SheafOfModules.forget _).mono_of_mono_map <| PresheafOfModules.mono_of_injective fun U ↦
    nativeTildeMapAppInjective f ((ModuleCat.mono_iff_injective f).mp ‹_›) U

/-- The functor `M ↦ M~` is left exact. Being a left adjoint, it is also right exact, so it sends
short exact sequences of `R`-modules to short exact sequences of `𝒪_{Spec R}`-modules. -/
local instance nativeTildeFunctorPreservesFiniteLimits : PreservesFiniteLimits (tilde.functor R) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mp inferInstance
    S hS).1, inferInstanceAs (Mono (tilde.map S.f))⟩


private theorem nativeTildeMapTopSurjective
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Surjective f.hom) :
    Function.Surjective ((tilde.map f).app ⊤) := by
  intro z
  obtain ⟨m,hm⟩ := (ConcreteCategory.bijective_of_isIso
    (tilde.toOpen N ⊤)).surjective z
  obtain ⟨m',hm'⟩ := hf m
  refine ⟨tilde.toOpen M ⊤ m',?_⟩
  change (tilde.map f).val.app (op ⊤) (tilde.toOpen M ⊤ m') = z
  exact (nativeTildeMapValAppToOpen f ⊤ m').trans
    ((congrArg (fun x : N => tilde.toOpen N ⊤ x) hm').trans hm)

theorem actual_native_noetherian_tilde_top_Hprime_succ_zero
    [IsNoetherianRing R] (n : ℕ) (M : ModuleCat.{u} R) :
    Subsingleton (cohomologyOn (tilde M) (n+1) ⊤) := by
  induction n using Nat.strongRecOn generalizing M with
  | ind n ih =>
    let S := injectiveCokernelSequence M
    have hS : S.ShortExact := injectiveCokernelSequence_shortExact M
    let T := S.map (tilde.functor R)
    have hT : T.ShortExact := hS.map_of_exact (tilde.functor R)
    let F := T.map (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec R))
    have hF : F.ShortExact := shortExact_map_toSheaf hT
    let _ : CategoryTheory.Injective S.X₂ :=
      inferInstanceAs (CategoryTheory.Injective (Injective.under M))
    let _ : Module.Injective R S.X₂ :=
      (Module.injective_iff_injective_object R S.X₂).mpr inferInstance
    let _ : TopCat.Presheaf.IsFlasque F.X₂.obj :=
      TauCeti.AlgebraicGeometry.isFlasque_tilde_of_injective S.X₂
    cases n with
    | zero =>
      have hLift : Function.Surjective (F.g.hom.app (op ⊤)) :=
        nativeTildeMapTopSurjective S.g ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
      exact CategoryTheory.Sheaf.H'.subsingleton_X₁_one hF ⊤ hLift
        (TauCeti.Topology.subsingleton_H'_succ_of_isFlasque F.X₂ 0 ⊤)
    | succ n =>
      exact CategoryTheory.Sheaf.H'.subsingleton_X₁ hF ⊤ (n+1) (ih n (Nat.lt_succ_self n) S.X₃)
        (TauCeti.Topology.subsingleton_H'_succ_of_isFlasque F.X₂ (n+1) ⊤)

theorem actual_native_noetherian_tilde_cohomology_succ_zero
    [IsNoetherianRing R] (n : ℕ) (M : ModuleCat.{u} R) :
    Subsingleton (Cohomology (tilde M) (n+1)) := by
  let F := (SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj (tilde M)
  exact (F.subsingleton_H_iff_subsingleton_H' (n+1) isTerminalTop).2
    (actual_native_noetherian_tilde_top_Hprime_succ_zero n M)

theorem actual_native_noetherian_spec_unit_succ_zero
    [IsNoetherianRing R] (n : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit (Spec R).ringCatSheaf) (n+1)) :=
  (AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
    (tildeSelf (R := R)) (n+1)).1
    (actual_native_noetherian_tilde_cohomology_succ_zero n (ModuleCat.of R R))

end
end BiranII.NativeNoetherianAffineTildeAcyclic
