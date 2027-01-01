import BiranIIOriginalPlaneDegreeOneMultiplier
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-! On the actual degree-one chart of the same chosen homogeneous
linear form, actual local twisting-sheaf generators show that its
pointwise multiplication morphism is a chart isomorphism. Pullback
along an actual morphism into the chart is therefore an isomorphism. -/
namespace BiranII.OriginalPlaneDegreeOneMultiplier
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

section Graded
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

theorem actual_native_graded_degree_one_mul_app_isIso (d : ℤ) (l : G 1)
    (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G (l : A)) :
    IsIso ((nativeGradedDegreeOneMul G d l).app V) := by
  let e := Proj.twistingSheaf.chartSectionsLinearEquiv d (l : A) l.property V hV
  let e' := Proj.twistingSheaf.chartSectionsLinearEquiv (d+1) (l : A) l.property V hV
  have hL : Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) V l =
      Proj.twistingSheaf.chartGenerator 1 (l : A) l.property V hV :=
    Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (l : A) l.property V hV
  have hEq (r : Γ(Proj G,V)) : (nativeGradedDegreeOneMul G d l).app V (e r) = e' r := by
    change (nativeGradedDegreeOneMul G d l).app V
      (Proj.twistingSheaf.chartSectionsLinearEquiv d (l : A) l.property V hV r) =
      Proj.twistingSheaf.chartSectionsLinearEquiv (d+1) (l : A) l.property V hV r
    rw [actual_native_graded_degree_one_mul_app,Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply,hL]
    exact ((Proj.twistingSheaf.mul G V d 1).map_smul₂ r
      (Proj.twistingSheaf.chartGenerator d (l : A) l.property V hV)
      (Proj.twistingSheaf.chartGenerator 1 (l : A) l.property V hV)).trans
        (congrArg (fun s : Γ(Proj.twistingSheaf G (d+1),V) => r • s)
          (Proj.twistingSheaf.mul_chartGenerator 1 (l : A) l.property V hV d))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t h
    obtain ⟨a,rfl⟩ := e.surjective s
    obtain ⟨b,rfl⟩ := e.surjective t
    rw [hEq,hEq] at h
    exact congrArg e (e'.injective h)
  · intro s
    obtain ⟨a,rfl⟩ := e'.surjective s
    exact ⟨e a,hEq a⟩

theorem actual_native_graded_degree_one_mul_pullback_isIso
    (d : ℤ) (l : G 1) {X : Scheme.{u}} (f : X ⟶ Proj G)
    (hRange : Set.range f ⊆ (Proj.basicOpen G (l : A) : Set (Proj G))) :
    IsIso ((pullback f).map (nativeGradedDegreeOneMul G d l)) := by
  let W := Proj.basicOpen G (l : A)
  have hR : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact hRange
  let q : X ⟶ W.toScheme := IsOpenImmersion.lift W.ι f hR
  have hq : q ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  let μ := nativeGradedDegreeOneMul G d l
  have hW : IsIso ((restrictFunctor W.ι).map μ) :=
    isIso_restrictFunctor_map_of_isIso_app μ W
      (fun V hV => actual_native_graded_degree_one_mul_app_isIso G d l V hV)
  let _ : IsIso ((pullback W.ι).map μ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback W.ι) μ).mp hW
  have hComp : IsIso (((pullback W.ι) ⋙ (pullback q)).map μ) := by
    change IsIso ((pullback q).map ((pullback W.ι).map μ))
    infer_instance
  change IsIso ((pullback f).map μ)
  rw [← hq]
  exact (NatIso.isIso_map_iff (pullbackComp q W.ι) μ).mp hComp

end Graded

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing

theorem actual_original_plane_degree_one_mul_app_isIso (k : Type u) [Field k]
    (d : ℤ) (l : planeGrading k 1) (V : (Proj (planeGrading k)).Opens)
    (hV : V ≤ Proj.basicOpen (planeGrading k) l.val) :
    IsIso ((originalPlaneDegreeOneMul k d l).app V) :=
  actual_native_graded_degree_one_mul_app_isIso (planeGrading k) d l V hV

theorem actual_original_plane_degree_one_mul_pullback_isIso (k : Type u) [Field k]
    (d : ℤ) (l : planeGrading k 1) {X : Scheme.{u}}
    (f : X ⟶ Proj (planeGrading k))
    (hRange : Set.range f ⊆ (Proj.basicOpen (planeGrading k) l.val : Set (Proj (planeGrading k)))) :
    IsIso ((AlgebraicGeometry.Scheme.Modules.pullback f).map
      (originalPlaneDegreeOneMul k d l)) :=
  actual_native_graded_degree_one_mul_pullback_isIso (planeGrading k) d l f hRange

end
end BiranII.OriginalPlaneDegreeOneMultiplier
