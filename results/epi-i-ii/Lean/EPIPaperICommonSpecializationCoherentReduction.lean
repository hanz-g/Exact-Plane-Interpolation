import EPIPaperICommonSpecializationCoherentCohomology

/-! I, §7.5. A generic subspace is bounded by its actual reduction image. Multiplication by the parameter is checked on any basis and follows from flatness over the trait. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
open TauCeti.AlgebraicGeometry
open BiranII.NativeClosedLineDiagram
universe u

section
/-! The actual reduction image of every generic linear condition for a coherent sheaf on which the parameter acts injectively. -/
variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X))]
include a
variable {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    {U : Scheme.{u}} [U.Over (Spec (.of L))] {g : U ⟶ Y}
    (b : IsPullback g (U ↘ Spec (.of L)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
include b
open Module

set_option maxRecDepth 3500 in
theorem coherent_image (P : Submodule L Γ((pullback g).obj V,⊤)) :
    ∃ B : Submodule K Γ((pullback i).obj V,⊤),
      (∀ w, w ∈ B ↔ ∃ z : Γ(V,⊤), g.pullbackSections V ⊤ z ∈ P ∧
        i.pullbackSections V ⊤ z = w) ∧
      Module.Finite L P ∧ finrank L P ≤ finrank K B := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of (PowerSeries K)))
  have := finite_cohomology_of_isProper (PowerSeries K) V 0
  have : Module.Finite (PowerSeries K) Γ(V,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv (PowerSeries K) Y V)
  have : RingHomSurjective (PowerSeries.constantCoeff (R:=K)) :=
    ⟨PowerSeries.constantCoeff_surj⟩
  have hπ : ¬IsUnit (PowerSeries.X : PowerSeries K) := by
    intro h
    simpa using h.map PowerSeries.constantCoeff
  have ht := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) L)).mpr
    (PowerSeries.X_ne_zero (R:=K))
  refine subspace hπ (restrict V a.toCommSq)
    (fun x => ((trait_kernel a V).2 x).mp) (restrict V b.toCommSq) ht ?_ P
  intro y _
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of (PowerSeries K)))
  obtain ⟨z,c,hc,hz,_⟩ := clear V b y
  exact ⟨z,algebraMap (PowerSeries K) L c,
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) L)).mpr hc,hz.symm⟩
end

section
/-! Only the reductions of integral sections in the prescribed generic subspace need to pass the special test. -/
variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation]
    [Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) Y PowerSeries.X))]
include a
variable {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    {U : Scheme.{u}} [U.Over (Spec (.of L))] {g : U ⟶ Y}
    (b : IsPullback g (U ↘ Spec (.of L)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
include b
open Module

theorem coherent_limit {G : Type*} [AddCommGroup G] [Module K G]
    (P : Submodule L Γ((pullback g).obj V,⊤)) (Q : Submodule K G) [Module.Finite K Q]
    (f : Γ((pullback i).obj V,⊤) →ₗ[K] G) (hf : Function.Injective f)
    (u : ∀ z : Γ(V,⊤), g.pullbackSections V ⊤ z ∈ P → f (i.pullbackSections V ⊤ z) ∈ Q) :
    Module.Finite L P ∧ finrank L P ≤ finrank K Q := by
  obtain ⟨B,w,hp,e⟩ := coherent_image a V b P
  have z : ∀ x : B, f x.val ∈ Q := by
    intro x
    obtain ⟨v,hv,hx⟩ := (w x.val).mp x.property
    rw [← hx]
    exact u v hv
  let j := (f.comp B.subtype).codRestrict Q z
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  exact ⟨hp,e.trans (LinearMap.finrank_le_finrank_of_injective hj)⟩
end

section
/-! The local test for regularity works on any open basis, including modules embedded into regular modules near the nodes. -/
open EPI.ActualPrincipalSpecialization
variable {X : Scheme.{u}} (V : X.Modules) (τ : Γ(X,⊤))

theorem mono_iff_regular {ι : Type*} (D : ι → X.Opens)
    (hD : TopologicalSpace.Opens.IsBasis (Set.range D)) :
    Mono (V.globalSectionsSmul τ) ↔ ∀ i, Function.Injective (fun x : Γ(V,D i) =>
      X.presheaf.map (D i).leTop.op τ • x) := by
  constructor
  · intro h i
    simp_rw [← native_scalar_app_eq_smul]
    exact (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor (D i)).map_mono (V.globalSectionsSmul τ))
  · intro h
    constructor
    intro M f g e
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    apply TopCat.Presheaf.IsSheaf.section_ext V.isSheaf
    intro x hx
    obtain ⟨W,⟨i,rfl⟩,hw,hwu⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hD hx
    let j : D i ⟶ U := homOfLE hwu
    refine ⟨D i,hwu,hw,?_⟩
    have z := congrArg (fun t : M ⟶ V => t.app U s) e
    apply h i
    dsimp only
    rw [← native_scalar_app_eq_smul,← native_scalar_app_eq_smul,
      restrict_native_scalar,restrict_native_scalar]
    exact congrArg (V.presheaf.map j.op) z

theorem regular_on_affines (h : ∀ U : X.affineOpens, Function.Injective
    (fun x : Γ(V,U.val) => X.presheaf.map U.val.leTop.op τ • x)) :
    Mono (V.globalSectionsSmul τ) := by
  apply (mono_iff_regular V τ (fun U : X.affineOpens => U.val) ?_).mpr h
  rw [show Set.range (fun U : X.affineOpens => U.val) = X.affineOpens from Subtype.range_coe]
  exact X.isBasis_affineOpens
end

section
/-! Flatness over the base ring alone supplies parameter regularity, even if the module is singular as a sheaf on the total space. -/
variable {X : Scheme.{u}} (V : X.Modules) (A : Type u) [CommRing A] [X.Over (Spec (.of A))]

def FlatOnAffines : Prop :=
  ∀ U : X.affineOpens,
    let _ : Module A Γ(V,U.val) := Module.compHom _
      ((X.presheaf.map U.val.leTop.op).hom.comp (baseRingToGlobalSections A X))
    Module.Flat A Γ(V,U.val)

theorem mono_of_flat (h : FlatOnAffines V A) {r : A} (hr : IsRegular r) :
    Mono (V.globalSectionsSmul (baseRingToGlobalSections A X r)) := by
  apply regular_on_affines
  intro U
  let _ : Module A Γ(V,U.val) := Module.compHom _
    ((X.presheaf.map U.val.leTop.op).hom.comp (baseRingToGlobalSections A X))
  have : Module.Flat A Γ(V,U.val) := h U
  have z := Module.Flat.isSMulRegular_of_isRegular (M:=Γ(V,U.val)) hr
  exact z

theorem parameter_mono {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    (h : FlatOnAffines V (PowerSeries K)) :
    Mono (V.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) X PowerSeries.X)) :=
  mono_of_flat V _ h ((Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr
    (mul_right_injective₀ PowerSeries.X_ne_zero))
end

end
end EPI.FastChain.Specialization
