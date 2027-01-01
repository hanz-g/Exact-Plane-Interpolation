import EPIPaperICommonNestedMarkedPlane094
import EPIPaperICommonNestedProperBlocks094
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import EPIPaperICommonNestedFamily094

/-! I 2.6. Simultaneous realization and the complete parameter assertion. -/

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
open EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open scoped Classical

section
/-! Paper I, Proposition 2.6. The marked plane family supplies all line extensions. -/
theorem smooth_integral {k : Type u} [Field k] [IsAlgClosed k] (f : Z ⟶ Spec (.of k))
    [Smooth f] [IsIntegral Z] : GeometricallyIntegral f := by
  obtain ⟨x,hx,-⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem f
    (Set.univ_nonempty : (Set.univ : Set Z).Nonempty)
  exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section (s := x) hx

attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [IsProper p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  [Smooth (X ↘ Spec (.of (ResidueField R)))] [IsIntegral X]
  {J : Type*} [Fintype J] [X.IsProjectiveOver (ResidueField R)]
  (I : J → X.IdealSheafData)
  [∀ a, IsIntegral (I a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  (d : ∀ a, (I a).IsEffectiveCartier)
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (hT : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  (marks : TowerMarks (ResidueField R) r T)

include s hs base hV hT marks

/-- The parameter assertion for the actual marked plane family.
Neither acyclicity, a curve-by-curve Picard lifting hypothesis nor
a presentation of the section functor is required. -/
theorem tower_blocks
    (z : ∀ a, classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) < 0)
    (onto : Function.Surjective (normalArrow (ResidueField R) I ∘
      kodairaSpencer (ResidueField R) (closedPoint R) p b)) :
    ∃ N : J → InvertibleSheaf Y, (∀ a, Nonempty ((divLine (d a)).obj ≅
      (pullback r).obj (N a).obj)) ∧ ∃ A : ∀ a, SectionModel p (N a),
      SectionBlocks (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
      ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) := by
  have := (marked_plane (ResidueField R) hV T hT).2.2.1
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of (ResidueField R))) (n:=2)
  have := smooth_integral (X ↘ Spec (.of (ResidueField R)))
  have : ∀ a, GeometricallyIntegral ((I a).subscheme ↘ Spec (.of (ResidueField R))) := by
    intro a
    have := SmoothOfRelativeDimension.smooth 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))
    exact smooth_integral _
  have ac := tower_acyclic (ResidueField R) hV T hT
  choose N u using fun a => tower_extension (ResidueField R) r T hV hT marks (divLine (d a))
  refine ⟨N, u, ?_⟩
  exact proper_blocks s hs base p b I d N (fun a => (u a).some) ac dim.le z onto
end

section
/-! Paper I, Proposition 2.6. Simultaneous directions and sections in a marked plane family. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [IsProper p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {J : Type*} [Fintype J]
  (I : J → X.IdealSheafData)
  [∀ a, IsIntegral (I a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((I a).subscheme ↘ Spec (.of (ResidueField R)))]
  (d : ∀ a, (I a).IsEffectiveCartier)
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (hT : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  (marks : TowerMarks (ResidueField R) r T)

include s hs base hV hT marks

/-- First two assertions of Proposition 2.6 together, with the same
central fibre, family, Kodaira–Spencer map and marked classes.
No frame or SNC condition is used in these two assertions. -/
theorem plane_directions :
    let H := marked_plane (ResidueField R) hV T hT
    letI := H.2.1
    letI := H.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    (∀ a, classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a)) < 0) →
    (Realizes (ResidueField R) (closedPoint R) p b I ↔
      Function.Surjective (normalArrow (ResidueField R) I ∘
        kodairaSpencer (ResidueField R) (closedPoint R) p b)) ∧
    (Realizes (ResidueField R) (closedPoint R) p b I →
    ∃ N : J → InvertibleSheaf Y, (∀ a, Nonempty ((divLine (d a)).obj ≅
      (pullback r).obj (N a).obj)) ∧ ∃ A : ∀ a, SectionModel p (N a),
      SectionBlocks (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
      ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (divisor (d a)) (divisor (d a))) := by
  refine fun z => ?_
  have H := marked_plane (ResidueField R) hV T hT
  have := H.1
  have := H.2.1
  have := H.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
  have e := negative_2_2 (ResidueField R) (closedPoint R) p b I d z
  exact ⟨e, fun q => tower_blocks s hs base p b I d hV T hT marks z (e.mp q)⟩
end

end
end EPI.Incidence.NormalDirections.Nested
