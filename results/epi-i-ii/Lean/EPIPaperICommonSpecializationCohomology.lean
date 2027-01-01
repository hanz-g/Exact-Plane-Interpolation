import EPIPaperICommonSpecializationRay
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import Mathlib.RingTheory.Nakayama

/-! I, §6. A single closed-fibre vanishing lifts cohomology on proper flat power-series families, with no H⁰ hypothesis. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! A proper principal reduction sequence lifts all classes in the preceding degree. Nakayama uses only vanishing on the closed fibre. -/
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))]
    (V : X.Modules) [V.IsFinitePresentation]
    {π : A} (hπ : π ∈ Ring.jacobson A)

include hπ in
theorem vanish_lift {W : X.Modules} {f : V ⟶ W}
    {z : V.globalSectionsSmul (baseRingToGlobalSections A X π) ≫ f = 0}
    (s : (ShortComplex.mk _ _ z).ShortExact) (q : ℕ)
    (hw : Subsingleton (Cohomology W (q+1))) :
    Subsingleton (Cohomology V (q+1)) ∧ Function.Surjective (cohomologyMap f q) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have := finite_cohomology_of_isProper A V (q+1)
  have onto : (⊤ : Submodule A (Cohomology V (q+1))) ≤ Ideal.span {π} • ⊤ := by
    intro y _
    obtain ⟨x,hx⟩ := (exact_cohomologyMap_cohomologyMap s (q+1) y).mp (hw.elim _ _)
    have e : π • x = y := by
      rw [base_smul_cohomology A X V,← Scheme.Modules.cohomologyMap_globalSectionsSmul_apply]
      exact hx
    rw [← e]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π)) Submodule.mem_top
  have h₀ : (⊤ : Submodule A (Cohomology V (q+1))) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {π}) _
      Module.Finite.fg_top onto (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ))
  have u : Subsingleton (Cohomology V (q+1)) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    exact (Submodule.mem_bot A).mp (h₀ ▸ (Submodule.mem_top (R:=A) (x:=x)))
  exact ⟨u,cohomologyMap_surjective s q _ rfl u⟩
end

section
/-! Identify restriction to any chosen closed fibre with restriction to the canonical image, keeping the actual adjunction unit. -/
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
variable {X C : Scheme.{u}} (V : X.Modules) (i : C ⟶ X) [IsClosedImmersion i]

theorem closed_transport (I : X.IdealSheafData) (e : I = i.ker) :
    ∃ w : nativePushPullLine I.subschemeι V ≅ nativePushPullLine i V,
      nativePushPullLineUnit I.subschemeι V ≫ w.hom = nativePushPullLineUnit i V := by
  have he : I.subschemeι.ker = i.ker := I.ker_subschemeι.trans e
  let l := IsClosedImmersion.lift I.subschemeι i he.le
  have : IsIso l := IsClosedImmersion.isIso_lift _ _ he
  have h : l ≫ I.subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  rw [← h]
  let p := nativePushPullLineCompositeRestriction I.subschemeι l V
  have : IsIso p := by
    unfold p nativePushPullLineCompositeRestriction nativePushPullLineUnit
    infer_instance
  exact ⟨asIso p,nativePushPullLineCompositeRestriction_unit _ _ _⟩

def closedRestriction (q : ℕ) : Cohomology V q →+ Cohomology ((pullback i).obj V) q :=
  (cohomologyPushforwardIso i ((pullback i).obj V) q).addCommGroupIsoToAddEquiv.toAddMonoidHom.comp
    (cohomologyMap (nativePushPullLineUnit i V) q)
end

section
/-! For an arbitrary closed immersion cut out by one regular global function, multiplication by it presents the pushforward of the restriction. -/
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram
variable {X C : Scheme.{u}} (V : X.Modules) (i : C ⟶ X) [IsClosedImmersion i]

theorem closed_sequence [V.IsQuasicoherent] (hV : isFiniteLocallyFree X V)
    (τ : Γ(X,⊤)) (hI : ∀ U : X.affineOpens, i.ker.ideal U =
      Ideal.span {(X.presheaf.map U.val.leTop.op τ)})
    (reg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op τ) * r)) :
    ∃ h : V.globalSectionsSmul τ ≫ nativePushPullLineUnit i V = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  obtain ⟨e,t⟩ := closed_transport V i i.ker rfl
  obtain ⟨z,s⟩ := sequence i.ker V τ hV hI reg
  have hz : V.globalSectionsSmul τ ≫ nativePushPullLineUnit i V = 0 := by
    rw [← t,← Category.assoc,z,Limits.zero_comp]
  refine ⟨hz,ShortComplex.shortExact_of_iso ?_ s⟩
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact (Category.id_comp _).trans t.symm
end

section
/-! Surjectivity in every degree from a single vanishing on the true closed fibre. No condition on lower cohomology. -/
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))]
    (V : X.Modules) [V.IsFinitePresentation]
    {π : A} (hπ : π ∈ Ring.jacobson A)
open BiranII.NativeClosedLineDiagram
variable {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i]

include hπ in
theorem proper_restrict (hV : isFiniteLocallyFree X V)
    (hI : ∀ U : X.affineOpens, i.ker.ideal U =
      Ideal.span {(X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X π))})
    (reg : ∀ U : X.affineOpens, Function.Injective (fun r : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op (baseRingToGlobalSections A X π)) * r))
    (q : ℕ) (hw : Subsingleton (Cohomology ((pullback i).obj V) (q+1))) :
    Subsingleton (Cohomology V (q+1)) ∧ Function.Surjective (closedRestriction V i q) := by
  obtain ⟨z,s⟩ := closed_sequence V i hV _ hI reg
  let e (n : ℕ) :=
    (cohomologyPushforwardIso i ((pullback i).obj V) n).addCommGroupIsoToAddEquiv
  have ht : Subsingleton (Cohomology (nativePushPullLine i V) (q+1)) :=
    (e (q+1)).injective.subsingleton
  obtain ⟨h,r⟩ := vanish_lift V hπ s q ht
  exact ⟨h,(e q).surjective.comp r⟩
end

section
/-! All H¹ classes on the special curve lift, for every vector bundle of the family. Negative degree, vanishing of H⁰ and constancy of the dimensions are unnecessary. -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
open Scheme.IdealSheafData
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include a

omit [Flat (Y ↘ Spec (.of (PowerSeries K)))] [IsProper (Y ↘ Spec (.of (PowerSeries K)))] in
theorem closed_immersion : IsClosedImmersion i := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  exact MorphismProperty.of_isPullback a.flip inferInstance

omit [Flat (Y ↘ Spec (.of (PowerSeries K)))] [IsProper (Y ↘ Spec (.of (PowerSeries K)))] in
theorem trait_generator (U : Y.affineOpens) :
    i.ker.ideal U = Ideal.span {(Y.presheaf.map U.val.leTop.op
      (baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X))} := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  let I := (CategoryTheory.Limits.pullback.fst (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))).ker
  have e : I = i.ker :=
    (ker_eq_comap_of_isPullback (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
      (IsPullback.of_hasPullback (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))).trans
      (ker_eq_comap_of_isPullback (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))) a).symm
  rw [← e]
  exact actual_native_DVR_closed_fibre_ideal K U

set_option maxRecDepth 3600 in
theorem lift_on_curve [C.IsProjectiveOver K] (hc : topologicalKrullDim C < (2 : ℕ))
    (V : Y.Modules) (hV : isFiniteLocallyFree Y V) :
    let _ : IsClosedImmersion i := closed_immersion a
    Subsingleton (Cohomology V 2) ∧ Function.Surjective (closedRestriction V i 1) := by
  intro h
  have : IsClosedImmersion i := h
  have : V.IsFinitePresentation := hV.2
  have hπ : (PowerSeries.X : PowerSeries K) ∈ Ring.jacobson (PowerSeries K) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  refine proper_restrict V hπ i hV (trait_generator a) (actual_native_DVR_flat_parameter_regular K) 1 ?_
  exact subsingleton_cohomology_of_topologicalKrullDim_lt K ((pullback i).obj V) hc
end

end
end EPI.FastChain.Specialization
