import EPIPaperICommonNestedSectionModel094
import EPIPaperICommonNestedCurveBlocks094

/-! I 2.6. Parameter blocks for extending lines in a proper smooth family. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open LineExtension
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
open IsLocalRing EPI.ActualNormalConnecting.Realized
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.SectionCurve
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module

section
/-! Paper I, Proposition 2.6. Parameter blocks without assumptions on dimensions or first order tests. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Flat p] [LocallyOfFinitePresentation p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  {J : Type*} [Fintype J] [X.IsProjectiveOver (ResidueField R)]
  [GeometricallyIntegral (X ↘ Spec (.of (ResidueField R)))]
  (I : J → X.IdealSheafData)
  [∀ a, IsIntegral (I a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  [∀ a, GeometricallyIntegral ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  (d : ∀ a, (I a).IsEffectiveCartier)
  (N : J → InvertibleSheaf Y) (u : ∀ a, (divLine (d a)).obj ≅ (pullback r).obj (N a).obj)
  (A : ∀ a, SectionModel p (N a))

include s hs base u

/-- The second assertion of 2.6 for any section models of the
extending lines. No first-order comparison or dimension is assumed. -/
theorem model_blocks (acyclic : Acyclic X) (dimension : topologicalKrullDim X ≤ 2)
    (z : ∀ a, classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) < 0)
    (onto : Function.Surjective (normalArrow (ResidueField R) I ∘
      kodairaSpencer (ResidueField R) (closedPoint R) p b)) :
    SectionBlocks (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
    ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) := by
  have : ∀ a, Module.Free R ((A a).Q.X 0) := fun a => (A a).free 0
  have : ∀ a, Module.Free R ((A a).Q.X 1) := fun a => (A a).free 1
  have : ∀ a, Module.Finite R ((A a).Q.X 0) := fun a => (A a).finite 0
  have : ∀ a, Module.Finite R ((A a).Q.X 1) := fun a => (A a).finite 1
  exact negative_blocks s hs base p b I d N u (fun a => (A a).test)
    acyclic dimension z onto
    (fun a => ((A a).central b (u a)).1)
    (fun a => ((A a).central b (u a)).2)
    (fun v a => (A a).at_direction s hs base p b v)
end

section
/-! Paper I, Proposition 2.6. Intrinsic section tests and regular parameters for a proper smooth family. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [IsProper p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  {J : Type*} [Fintype J] [X.IsProjectiveOver (ResidueField R)]
  [GeometricallyIntegral (X ↘ Spec (.of (ResidueField R)))]
  (I : J → X.IdealSheafData)
  [∀ a, IsIntegral (I a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  [∀ a, GeometricallyIntegral ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  (d : ∀ a, (I a).IsEffectiveCartier)
  (N : J → InvertibleSheaf Y) (u : ∀ a, (divLine (d a)).obj ≅ (pullback r).obj (N a).obj)

include s hs base u

/-- Proposition 2.6, parameter assertion for a proper smooth family
with line bundles extending the negative curves. The section models,
all base changes, central dimensions and parameter blocks are outputs. -/
theorem proper_blocks (acyclic : Acyclic X) (dimension : topologicalKrullDim X ≤ 2)
    (z : ∀ a, classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) < 0)
    (onto : Function.Surjective (normalArrow (ResidueField R) I ∘
      kodairaSpencer (ResidueField R) (closedPoint R) p b)) :
    ∃ A : ∀ a, SectionModel p (N a),
      SectionBlocks (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
      ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) := by
  let A (a : J) := (exists_model p (N a)).some
  exact ⟨A, model_blocks s hs base p b I d N u A acyclic dimension z onto⟩
end

end
end EPI.Incidence.NormalDirections.Nested
