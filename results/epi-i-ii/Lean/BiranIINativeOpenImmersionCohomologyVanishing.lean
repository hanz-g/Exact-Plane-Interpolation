import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import Mathlib.Topology.Sheaves.Functors

/-! Comparison of vanishing on the actual image of an open immersion and on the actual
restricted line. The abelian restriction is exact, carries flasque sheaves to flasque sheaves,
and its sections on top are the original sections on the image. Dimension shifting gives the
comparison without the extension-by-zero API. -/
namespace BiranII.NativeOpenImmersionCohomologyVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private abbrev abRestrict {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :=
  j.opensFunctor.sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

private instance abRestrict_rightAdjoint {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] : (abRestrict j).IsRightAdjoint :=
  inferInstanceAs ((j.opensFunctor).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).IsRightAdjoint

private instance abRestrict_leftAdjoint {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] : (abRestrict j).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (j.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u})

private instance abRestrict_additive {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] : (abRestrict j).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem abRestrict_map_shortExact {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (S : ShortComplex (X.toTopCat.Sheaf AddCommGrpCat.{u}))
    (hS : S.ShortExact) : (S.map (abRestrict j)).ShortExact := by
  let _ : (abRestrict j).IsLeftAdjoint := abRestrict_leftAdjoint j
  let _ : PreservesColimitsOfSize.{0,0} (abRestrict j) :=
    (Adjunction.ofIsLeftAdjoint (abRestrict j)).leftAdjoint_preservesColimits
  let _ : PreservesFiniteColimits (abRestrict j) :=
    PreservesColimitsOfSize0.preservesFiniteColimits (abRestrict j)
  exact hS.map_of_exact (abRestrict j)

private theorem abRestrict_flasque {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (F : X.toTopCat.Sheaf AddCommGrpCat.{u}) [TopCat.Presheaf.IsFlasque F.obj] :
    TopCat.Presheaf.IsFlasque ((abRestrict j).obj F).obj := by
  constructor
  intro U V i
  change Epi (F.obj.map (j.opensFunctor.map i.unop).op)
  infer_instance

private theorem Hprime_open_image_succ_zero_iff
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (n : ℕ) (F : X.toTopCat.Sheaf AddCommGrpCat.{u}) :
    Subsingleton (F.H' (n+1) j.opensRange) ↔
      Subsingleton (((abRestrict j).obj F).H' (n+1) (⊤ : Y.Opens)) := by
  induction n generalizing F with
  | zero =>
    let S := injectiveCokernelSequence F
    have hS : S.ShortExact := injectiveCokernelSequence_shortExact F
    let T := S.map (abRestrict j)
    have hT : T.ShortExact := abRestrict_map_shortExact j S hS
    let _ : TopCat.Presheaf.IsFlasque S.X₂.obj := TauCeti.Topology.isFlasque_of_injective S.X₂
    let _ : TopCat.Presheaf.IsFlasque T.X₂.obj := abRestrict_flasque j S.X₂
    have hSX : Subsingleton (S.X₂.H' 1 j.opensRange) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque S.X₂ 0 j.opensRange
    have hTY : Subsingleton (T.X₂.H' 1 (⊤ : Y.Opens)) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque T.X₂ 0 ⊤
    have htop : j.opensFunctor.obj (⊤ : Y.Opens) = j.opensRange :=
      j.image_top_eq_opensRange
    have hSurj :
        Function.Surjective (S.g.hom.app (op (j.opensFunctor.obj (⊤ : Y.Opens)))) =
          Function.Surjective (S.g.hom.app (op j.opensRange)) :=
      congrArg (fun W : X.Opens => Function.Surjective (S.g.hom.app (op W))) htop
    constructor
    · intro h
      apply Sheaf.H'.subsingleton_X₁_one hT ⊤ _ hTY
      change Function.Surjective (S.g.hom.app (op (j.opensFunctor.obj (⊤ : Y.Opens))))
      exact Eq.mpr hSurj (Sheaf.H'.g_hom_app_surjective hS j.opensRange h)
    · intro h
      apply Sheaf.H'.subsingleton_X₁_one hS j.opensRange _ hSX
      have hLift := Sheaf.H'.g_hom_app_surjective hT ⊤ h
      change Function.Surjective (S.g.hom.app (op (j.opensFunctor.obj (⊤ : Y.Opens)))) at hLift
      exact Eq.mp hSurj hLift
  | succ n ih =>
    let S := injectiveCokernelSequence F
    have hS : S.ShortExact := injectiveCokernelSequence_shortExact F
    let T := S.map (abRestrict j)
    have hT : T.ShortExact := abRestrict_map_shortExact j S hS
    let _ : TopCat.Presheaf.IsFlasque S.X₂.obj := TauCeti.Topology.isFlasque_of_injective S.X₂
    let _ : TopCat.Presheaf.IsFlasque T.X₂.obj := abRestrict_flasque j S.X₂
    have hSX (q : ℕ) : Subsingleton (S.X₂.H' (q+1) j.opensRange) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque S.X₂ q j.opensRange
    have hTY (q : ℕ) : Subsingleton (T.X₂.H' (q+1) (⊤ : Y.Opens)) :=
      TauCeti.Topology.subsingleton_H'_succ_of_isFlasque T.X₂ q ⊤
    have hI := ih S.X₃
    constructor
    · intro h
      have hsQ := Sheaf.H'.subsingleton_X₃ hS j.opensRange (n+1) (hSX n) h
      exact Sheaf.H'.subsingleton_X₁ hT ⊤ (n+1) (hI.mp hsQ) (hTY (n+1))
    · intro h
      have htQ := Sheaf.H'.subsingleton_X₃ hT ⊤ (n+1) (hTY n) h
      exact Sheaf.H'.subsingleton_X₁ hS j.opensRange (n+1) (hI.mpr htQ) (hSX (n+1))

theorem actual_native_open_immersion_cohomology_succ_zero_iff
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (n : ℕ) :
    Subsingleton (cohomologyOn M (n+1) j.opensRange) ↔
      Subsingleton (Cohomology (M.restrict j) (n+1)) := by
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let G := (abRestrict j).obj F
  change Subsingleton (F.H'.{u} (n+1) j.opensRange) ↔ Subsingleton (G.H.{u} (n+1))
  exact (Hprime_open_image_succ_zero_iff j n F).trans
    (G.subsingleton_H_iff_subsingleton_H' (n+1) isTerminalTop).symm

end
end BiranII.NativeOpenImmersionCohomologyVanishing
