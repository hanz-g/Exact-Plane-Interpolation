import EPIPaperICommonSpecializationDivisibleKernel

/-! I, §7.5. On the given smooth marked chart a frame supplies regularity, and the same special nodal hypothesis that gives comparison injectivity extends it to the total family. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwistedNode
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {x : X}

section
/-! Flatness of the marked open and its explicit frame make every regular base scalar injective on that chart. -/
open EPI.ActualPrincipalSpecialization EPI.FastChain.LineCover
variable {A : Type u} [CommRing A] [X.Over (Spec (.of A))]
    [Flat (U.ι ≫ (X ↘ Spec (.of A)))]

theorem marked_flat (u : IsAffineOpen U) :
    ((X.presheaf.map U.leTop.op).hom.comp (baseRingToGlobalSections A X)).Flat := by
  have : IsAffine U.toScheme := u
  have l : (Scheme.ΓSpecIso (.of A)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have r : U.topIso.hom.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have q := l.comp ((U.ι ≫ (X ↘ Spec (.of A))).flat_appTop.comp r)
  have e : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map U.leTop.op := by
    erw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_hom,← X.presheaf.map_comp]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  rw [← CommRingCat.hom_comp,Scheme.Hom.comp_appTop,Category.assoc,e] at q
  exact q

theorem framed_regular (u : IsAffineOpen U) {ι : Type}
    (B : Frame M U ι) {a : A} (h : IsRegular a) :
    Function.Injective ((M.globalSectionsSmul (baseRingToGlobalSections A X a)).app U) := by
  let f := (X.presheaf.map U.leTop.op).hom.comp (baseRingToGlobalSections A X)
  let : Algebra A Γ(X,U) := f.toAlgebra
  have : Module.Flat A Γ(X,U) := marked_flat (A:=A) u
  have g := Module.Flat.isSMulRegular_of_isRegular (M:=Γ(X,U)) h
  intro s t e
  rw [native_scalar_app_eq_smul,native_scalar_app_eq_smul] at e
  apply B.repr.injective
  ext i
  apply g
  have w := congrArg B.repr e
  erw [B.repr.map_smul,B.repr.map_smul] at w
  exact congrArg (fun v : ι →₀ Γ(X,U) => v i) w
end

section
/-! The same special nodal hypothesis used for the normalization comparison already ensures regularity of the parameter on the total coherent model. -/
open TauCeti.AlgebraicGeometry EPI.FastChain.LineCover
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [IsProper (X ↘ Spec (.of (PowerSeries K)))] [M.IsFinitePresentation]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
include a

theorem regular_from_special {ι : Type} (b : IsAffineOpen U) (B : Frame M U ι)
    (d : DenseDetection ((pullback i).obj M) (i ⁻¹ᵁ U)) :
    Mono (M.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) X PowerSeries.X)) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of (PowerSeries K)))
  have : IsClosedImmersion i := closed_immersion a
  apply parameter_regular_from_mark _ b _ d (trait_generator a)
  have : Smooth (U.ι ≫ (X ↘ Spec (.of (PowerSeries K)))) := SmoothOfRelativeDimension.smooth 1 _
  apply framed_regular b B
  exact (Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr
    (mul_right_injective₀ PowerSeries.X_ne_zero)

theorem regular_from_nodes [IsIntegral C] {ι : Type} (b : IsAffineOpen U) (B : Frame M U ι)
    {D : Set C} (k : D.Finite) (c : ∀ x ∈ D, IsClosed ({x} : Set C))
    (w : ∀ x ∈ D, NodeAt ((pullback i).obj M) x K)
    (t : ∀ x ∉ D, Module.IsTorsionFree (C.presheaf.stalk x) (((pullback i).obj M).presheaf.stalk x))
    (u : Nonempty (i ⁻¹ᵁ U)) :
    Mono (M.globalSectionsSmul (baseRingToGlobalSections (PowerSeries K) X PowerSeries.X)) := by
  have : IsProper (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback a inferInstance
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of K))
  exact regular_from_special a b B (dense_at_nodes k c w t u)
end

end
end EPI.FastChain.Specialization
