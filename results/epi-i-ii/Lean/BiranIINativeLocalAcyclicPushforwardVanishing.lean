import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import Mathlib.Topology.Sheaves.LocallySurjective
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-! Vanishing comparison for an actual pushforward from a cofinal basis of genuinely acyclic
preimage opens. This uses only the sheaf injective-cokernel sequence, not a
higher-direct-image/Leray backend. It is a vanishing equivalence, not a ground-linear
comparison. -/
namespace BiranII.NativeLocalAcyclicPushforwardVanishing
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

private abbrev abPush {X Y : TopCat.{u}} (p : X ⟶ Y) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} p

private theorem epi_of_basis_lifts {Y : TopCat.{u}}
    {F G : Y.Sheaf AddCommGrpCat.{u}} (f : F ⟶ G)
    {ι : Type v} (V : ι → Opens Y) (hV : Opens.IsBasis (Set.range V))
    (hf : ∀ i, Function.Surjective (f.hom.app (op (V i)))) : Epi f := by
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi f).1 ?_
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro W s x hx
  obtain ⟨O,⟨i,rfl⟩,hxO,hOW⟩ := Opens.isBasis_iff_nbhd.mp hV hx
  obtain ⟨t,ht⟩ := hf i (G.obj.map (homOfLE hOW).op s)
  exact ⟨V i,hOW,⟨t,ht⟩,hxO⟩

private theorem pushforward_shortExact_of_basis_HOne
    {X Y : TopCat.{u}} (p : X ⟶ Y)
    {ι : Type v} (V : ι → Opens Y) (hV : Opens.IsBasis (Set.range V))
    {S : ShortComplex (X.Sheaf AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h : ∀ i, Subsingleton (S.X₁.H' 1 ((Opens.map p).obj (V i)))) :
    (S.map (abPush p)).ShortExact := by
  let G := abPush p
  let _ : Mono S.f := hS.mono_f
  have hE : Epi (G.map S.g) := by
    apply epi_of_basis_lifts (G.map S.g) V hV
    intro i
    exact Sheaf.H'.g_hom_app_surjective hS ((Opens.map p).obj (V i)) (h i)
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance)
    (Functor.map_mono G S.f) hE

private theorem pushforward_Hprime_succ_zero_iff
    {X Y : TopCat.{u}} (p : X ⟶ Y)
    {ι : Type v} (V : ι → Opens Y) (hV : Opens.IsBasis (Set.range V))
    (n : ℕ) (F : X.Sheaf AddCommGrpCat.{u})
    (hF : ∀ i q, Subsingleton (F.H' (q+1) ((Opens.map p).obj (V i)))) :
    Subsingleton (((abPush p).obj F).H' (n+1) (⊤ : Opens Y)) ↔
      Subsingleton (F.H' (n+1) (⊤ : Opens X)) := by
  induction n generalizing F with
  | zero =>
    let S := injectiveCokernelSequence F
    have hS : S.ShortExact := injectiveCokernelSequence_shortExact F
    let T := S.map (abPush p)
    have hT : T.ShortExact :=
      pushforward_shortExact_of_basis_HOne p V hV hS (fun i => hF i 0)
    let _ : TopCat.Presheaf.IsFlasque S.X₂.obj :=
      TauCeti.Topology.isFlasque_of_injective S.X₂
    let _ : TopCat.Presheaf.IsFlasque T.X₂.obj :=
      TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.obj p
    have hSX : Subsingleton (S.X₂.H' 1 (⊤ : Opens X)) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque S.X₂ 0 ⊤
    have hTY : Subsingleton (T.X₂.H' 1 (⊤ : Opens Y)) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque T.X₂ 0 ⊤
    have htop : (Opens.map p).obj (⊤ : Opens Y) = (⊤ : Opens X) := by simp
    have hSurj :
        Function.Surjective (S.g.hom.app (op ((Opens.map p).obj (⊤ : Opens Y)))) =
          Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) :=
      congrArg (fun W : Opens X => Function.Surjective (S.g.hom.app (op W))) htop
    constructor
    · intro h
      apply Sheaf.H'.subsingleton_X₁_one hS ⊤ _ hSX
      have hLift := Sheaf.H'.g_hom_app_surjective hT ⊤ h
      change Function.Surjective
        (S.g.hom.app (op ((Opens.map p).obj (⊤ : Opens Y)))) at hLift
      exact Eq.mp hSurj hLift
    · intro h
      apply Sheaf.H'.subsingleton_X₁_one hT ⊤ _ hTY
      change Function.Surjective
        (S.g.hom.app (op ((Opens.map p).obj (⊤ : Opens Y))))
      exact Eq.mpr hSurj (Sheaf.H'.g_hom_app_surjective hS ⊤ h)
  | succ n ih =>
    let S := injectiveCokernelSequence F
    have hS : S.ShortExact := injectiveCokernelSequence_shortExact F
    let T := S.map (abPush p)
    have hT : T.ShortExact :=
      pushforward_shortExact_of_basis_HOne p V hV hS (fun i => hF i 0)
    let _ : TopCat.Presheaf.IsFlasque S.X₂.obj :=
      TauCeti.Topology.isFlasque_of_injective S.X₂
    let _ : TopCat.Presheaf.IsFlasque T.X₂.obj :=
      TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.obj p
    have hQ (i : ι) (q : ℕ) :
        Subsingleton (S.X₃.H' (q+1) ((Opens.map p).obj (V i))) :=
      Sheaf.H'.subsingleton_X₃ hS ((Opens.map p).obj (V i)) (q+1)
        (TauCeti.Topology.subsingleton_H'_succ_of_isFlasque S.X₂ q _)
        (hF i (q+1))
    have hSX (q : ℕ) : Subsingleton (S.X₂.H' (q+1) (⊤ : Opens X)) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque S.X₂ q ⊤
    have hTY (q : ℕ) : Subsingleton (T.X₂.H' (q+1) (⊤ : Opens Y)) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque T.X₂ q ⊤
    have hI := ih S.X₃ hQ
    constructor
    · intro h
      have htQ := Sheaf.H'.subsingleton_X₃ hT ⊤ (n+1) (hTY n) h
      exact Sheaf.H'.subsingleton_X₁ hS ⊤ (n+1) (hI.mp htQ) (hSX (n+1))
    · intro h
      have hsQ := Sheaf.H'.subsingleton_X₃ hS ⊤ (n+1) (hSX n) h
      exact Sheaf.H'.subsingleton_X₁ hT ⊤ (n+1) (hI.mpr hsQ) (hTY (n+1))

theorem actual_native_pushforward_higher_zero_iff_of_basis
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    {ι : Type v} (V : ι → Y.Opens) (hV : Opens.IsBasis (Set.range V))
    (M : X.Modules)
    (hM : ∀ i q, Subsingleton (cohomologyOn M (q+1) (p ⁻¹ᵁ V i))) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pushforward p).obj M) (n+1)) ↔
      Subsingleton (Cohomology M (n+1)) := by
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let G := (abPush p.base).obj F
  change Subsingleton (G.H.{u} (n+1)) ↔ Subsingleton (F.H.{u} (n+1))
  exact (G.subsingleton_H_iff_subsingleton_H' (n+1) isTerminalTop).trans
    ((pushforward_Hprime_succ_zero_iff p.base V hV n F hM).trans
      (F.subsingleton_H_iff_subsingleton_H' (n+1) isTerminalTop).symm)

end
end BiranII.NativeLocalAcyclicPushforwardVanishing
