import BiranIINativeNoetherianAffineTildeAcyclic
import BiranIINativeOpenImmersionCohomologyVanishing
import BiranIINativeCofinalSiteTensorFrame
import EPIActualPullbackOpenFrame
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Topology.Sheaves.MayerVietoris
import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda

/-! The finite-cover induction is adapted from the pinned Tau Ceti contributors'
AlgebraicGeometry.Cohomology.FiniteCover (Copyright 2026, Apache-2.0). Rather than importing the
scheme-level affine/Mayer–Vietoris backend, the proof uses the actual derived site
Mayer–Vietoris square, the actual Noetherian affine tilde resolution and literal rank-one frame
restriction/pullback. The final uniform bound is for every actual residue fibre of the same
proper family, using one finite framed affine cover of the total space. -/
namespace BiranII.NativeFiniteFramedAffineCoverHigherVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open BiranII.NativeNoetherianAffineTildeAcyclic
open BiranII.NativeOpenImmersionCohomologyVanishing BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

private theorem native_sup_succ
    {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (n : ℕ)
    (hUV : Subsingleton (cohomologyOn M n (U ⊓ V)))
    (hU : Subsingleton (cohomologyOn M (n+1) U))
    (hV : Subsingleton (cohomologyOn M (n+1) V)) :
    Subsingleton (cohomologyOn M (n+1) (U ⊔ V)) :=
  (Opens.mayerVietorisSquare U V).subsingleton_H'_X₄
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) n (n+1) rfl hUV hU hV

theorem actual_native_cohomologyOn_sup_zero_of_finite_acyclic_cover
    {X : Scheme.{u}} (M : X.Modules) {ι : Type v} {s : Finset ι} (hs : s.Nonempty)
    (U : ι → X.Opens)
    (hU : ∀ t ⊆ s, t.Nonempty → ∀ i, Subsingleton (cohomologyOn M (i+1) (t.inf U)))
    (n : ℕ) (hn : s.card ≤ n) :
    Subsingleton (cohomologyOn M n (s.sup U)) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by have := hs.card_pos; omega⟩
  induction hs using Finset.Nonempty.cons_induction generalizing U n with
  | singleton a =>
    simpa using hU {a} subset_rfl (Finset.singleton_nonempty a) n
  | cons a s ha hs ih =>
    rw [Finset.card_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by have := hs.card_pos; omega⟩
    have hsub : s ⊆ Finset.cons a s ha := Finset.subset_cons ha
    rw [Finset.sup_cons]
    refine native_sup_succ M (m+1) ?_ ?_ ?_
    · rw [Finset.sup_inf_distrib_left]
      refine ih (fun i ↦ U a ⊓ U i) (fun t ht ht' j ↦ ?_) m (by omega)
      have h := hU (Finset.cons a t (fun h ↦ ha (ht h))) (Finset.cons_subset_cons.mpr ht)
        (Finset.cons_nonempty _) j
      rwa [Finset.inf_cons, ← Finset.inf_const ht' (U a), ← Finset.inf_inf] at h
    · simpa using hU {a} (by simp) (Finset.singleton_nonempty a) (m+1)
    · exact ih U (fun t ht ↦ hU t (ht.trans hsub)) (m+1) (by omega)

theorem actual_native_framed_affine_open_higher_zero
    {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules)
    (V : X.Opens) (hAff : IsAffineOpen V)
    (e : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι) (q : ℕ) :
    Subsingleton (cohomologyOn M (q+1) V) := by
  let _ : IsNoetherianRing Γ(X,V) :=
    IsLocallyNoetherian.component_noetherian ⟨V,hAff⟩
  let f : Spec Γ(X,V) ⟶ V.toScheme := hAff.isoSpec.inv
  let j : Spec Γ(X,V) ⟶ X := hAff.fromSpec
  let _ : IsOpenImmersion f := inferInstance
  let _ : IsOpenImmersion j := hAff.isOpenImmersion_fromSpec
  let eJ : M.restrict j ≅ SheafOfModules.unit (Spec Γ(X,V)).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorComp f V.ι).app M ≪≫
      (Scheme.Modules.restrictFunctor f).mapIso e.symm ≪≫ Scheme.Modules.restrictUnitIso f
  have hZ := actual_native_noetherian_spec_unit_succ_zero (R := Γ(X,V)) q
  have hJ : Subsingleton (Cohomology (M.restrict j) (q+1)) :=
    (Scheme.Modules.subsingleton_cohomology_congr eJ (q+1)).mpr hZ
  have hRange : j.opensRange = V := hAff.opensRange_fromSpec
  have hh := actual_native_open_immersion_cohomology_succ_zero_iff j M q
  rw [hRange] at hh
  exact hh.mpr hJ

theorem actual_native_finite_framed_affine_cover_higher_zero
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (M : X.Modules) {ι : Type v} {s : Finset ι} (hs : s.Nonempty)
    (U : ι → X.Opens) (hAff : ∀ i ∈ s, IsAffineOpen (U i))
    (hFrame : ∀ i ∈ s, Nonempty
      (SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι))
    (hCov : s.sup U = ⊤) (n : ℕ) (hn : s.card ≤ n) :
    Subsingleton (Cohomology M n) := by
  have hA (t : Finset ι) (ht : t ⊆ s) (ht' : t.Nonempty) (q : ℕ) :
      Subsingleton (cohomologyOn M (q+1) (t.inf U)) := by
    have hW : IsAffineOpen (t.inf U) := by
      rw [Finset.inf_eq_iInf]
      exact IsAffineOpen.biInf _ t.finite_toSet ht' (fun i hi => hAff i (ht hi))
    obtain ⟨i,hi⟩ := ht'
    obtain ⟨e⟩ := hFrame i (ht hi)
    exact actual_native_framed_affine_open_higher_zero M (t.inf U) hW
      (restrictNativeFrame M (homOfLE (Finset.inf_le (f := U) hi)) e) q
  have h := actual_native_cohomologyOn_sup_zero_of_finite_acyclic_cover M hs U hA n hn
  rw [hCov] at h
  exact (cohomologyOnTopIso M n).symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton

theorem actual_native_exists_finite_framed_affine_cover
    {X : Scheme.{u}} [CompactSpace X] [Nonempty X]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ (s : Finset X) (U : X → X.Opens), s.Nonempty ∧ s.sup U = ⊤ ∧
      (∀ i ∈ s, IsAffineOpen (U i)) ∧
      (∀ i ∈ s, Nonempty
        (SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι)) := by
  classical
  have h (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Nonempty (SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) := by
    obtain ⟨V,_,hx,e⟩ := actual_affine_cofinal_native_frames M hM ⊤ x (Opens.mem_top x)
    exact ⟨V.val,V.property,hx,e⟩
  choose U hUa hxU e using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hxU x⟩)
  have hCov : s.sup U = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact (Finset.le_sup (f := U) hy) hxy
  have hs' : s.Nonempty := by
    let x : X := Classical.choice inferInstance
    obtain ⟨y,hy,_⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨y,hy⟩
  exact ⟨s,U,hs',hCov,fun i _ => hUa i,fun i _ => e i⟩

theorem actual_native_finite_framed_affine_cover_pullback_higher_zero
    {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    (M : X.Modules) {ι : Type v} {s : Finset ι} (hs : s.Nonempty)
    (U : ι → X.Opens) (hAff : ∀ i ∈ s, IsAffineOpen (U i))
    (hFrame : ∀ i ∈ s, Nonempty
      (SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι))
    (hCov : s.sup U = ⊤) (n : ℕ) (hn : s.card ≤ n) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback f).obj M) n) := by
  classical
  let V : ι → Y.Opens := fun i => f ⁻¹ᵁ U i
  have hCov' : s.sup V = ⊤ := by
    have h : ∀ t : Finset ι, t.sup V = f ⁻¹ᵁ (t.sup U) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t _ha ih =>
        simp only [Finset.sup_insert, Scheme.Hom.preimage_sup]
        exact congrArg (fun W : Y.Opens => V a ⊔ W) ih
    rw [h s,hCov,Scheme.Hom.preimage_top]
  exact actual_native_finite_framed_affine_cover_higher_zero
    ((Scheme.Modules.pullback f).obj M) hs V
    (fun i hi => (hAff i hi).preimage f)
    (fun i hi => ⟨pullbackOpenFrame f (U i) M (Classical.choice (hFrame i hi))⟩)
    hCov' n hn

theorem actual_native_proper_framed_line_uniform_fibre_higher_zero
    {R : Type u} [CommRing R] {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    ∃ N : ℕ, ∀ (q : PrimeSpectrum R) (n : ℕ), N ≤ n →
      Subsingleton (Cohomology ((Scheme.Modules.pullback
        (pullback.fst p (Spec.map (CommRingCat.ofHom
          (algebraMap R q.asIdeal.ResidueField))))).obj M) n) := by
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨s,U,hs,hCov,hAff,hFrame⟩ := actual_native_exists_finite_framed_affine_cover M hM
  refine ⟨s.card,fun q n hn => ?_⟩
  let a := Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))
  let Y := pullback p a
  let f : Y ⟶ X := pullback.fst p a
  let r : Y ⟶ Spec (CommRingCat.of q.asIdeal.ResidueField) := pullback.snd p a
  let ha : IsAffineHom a := AlgebraicGeometry.isAffineHom_of_isAffine a
  let hAffBase : MorphismProperty.IsStableUnderBaseChange
      (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.isAffineHom_isStableUnderBaseChange
  let _ : IsAffineHom f :=
    hAffBase.of_isPullback (IsPullback.of_hasPullback p a).flip ha
  let _ : IsProper r := inferInstance
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian r
  let _ : IsSeparated (terminal.from Y) := by
    rw [← terminal.comp_from r]
    infer_instance
  let _ : IsAffineHom (pullback.diagonal (terminal.from Y)) := inferInstance
  exact actual_native_finite_framed_affine_cover_pullback_higher_zero f M hs U hAff hFrame hCov n hn

end
end BiranII.NativeFiniteFramedAffineCoverHigherVanishing
