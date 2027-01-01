import EPIPaperICommonMotionRelativeSlice094
import EPIPaperICommonMotionKSLog094
import EPIPaperICommonNestedPlaneFamily094

/-! I, Proposition 2.6. Simultaneous normal directions in a marked plane family, including the logarithmic criterion. -/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}}
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow
open EPI.ExtRow.Thickening EPI.Incidence.Coble.NormalPencil
open IsLocalRing EPI.ActualNormalConnecting.Realized
open LineExtension
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module

section
/-! Paper I, Proposition 2.6. A relative chart presentation of the full fixed-frame family. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))] {V : Type u} [AddCommGroup V] [Module (ResidueField R) V]
  {n : ℕ} (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (p : Y ⟶ Spec (.of R)) (r : X ⟶ Y)

/-- Relative chart presentation of the blowup of the ordered
configuration with four fixed points. It only involves the coordinate
description of the family, its marking and the fibre, with no
conormal, Kodaira-Spencer, or vanishing hypothesis. -/
structure FullMarkedSlice where
  exceptional : Fin n → X.IdealSheafData
  integral : ∀ i, IsIntegral (exceptional i).subscheme
  smooth : ∀ i, SmoothOfRelativeDimension 1
    ((exceptional i).subscheme ↘ Spec (.of (ResidueField R)))
  cartier : ∀ i, (exceptional i).IsEffectiveCartier
  classes : ∀ i, Coble.SectionCurve.divisor (cartier i) =
    totalClass (line (ResidueField R) V) T 0 (-Pi.single i 1)
  axes : axesOn exceptional (baseForms (ResidueField R) T.toBase)
  away : ∀ x : X, (∀ i, x ∉ Set.range (exceptional i).subschemeι) → openAt T.toBase x
  basis : Module.Basis (Fin 3) (ResidueField R) V
  points : Fin n → Fin 3 → ResidueField R
  affine : AffineCentres basis T.toBase exceptional axes points
  frame : Frame.Marking (ResidueField R) points
  blowdown : Y ⟶ Proj (homogeneousSubmodule (ResidueField R) V)
  restricts : r ≫ blowdown = T.toBase
  commutes : blowdown ≫ (Proj (homogeneousSubmodule (ResidueField R) V)) ↘
    Spec (.of (ResidueField R)) = p ≫ (Spec (.of R)) ↘ Spec (.of (ResidueField R))
  offsets : Fin n → Fin 2 → maximalIdeal R
  relative : FixedSlice p blowdown restricts exceptional axes frame.indices offsets

theorem FullMarkedSlice.atlas (H : FullMarkedSlice T p r) :
    BlowupAtlas (ResidueField R) T.toBase H.exceptional H.axes :=
  ⟨H.away,fun i y => ⟨(H.relative.charts i y).choose⟩⟩
end

section
/-! Paper I, Proposition 2.6. The logarithmic criterion from the relative chart model. -/
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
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
include s hs base hV hT

/-- Last assertion of the proposition on a full slice. The
independence of the centre parameters is used only to construct the
required directions on the base. -/
theorem full_slice_log (H : FullMarkedSlice T p r) :
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    (∀ a, classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a)) < 0) →
    (∀ x, CrossingsAt (ResidueField R) I x) →
    (Function.Surjective (normalArrow (ResidueField R) I ∘
      kodairaSpencer (ResidueField R) (closedPoint R) p b) ↔
      Subsingleton (Cohomology
        (functional (logTangent (ResidueField R) I) ⊗
          differentialForms (ResidueField R) (X ↘ Spec (.of (ResidueField R))) 2) 0)) := by
  refine fun negative snc => ?_
  have M := marked_plane (ResidueField R) hV T hT
  have := M.1
  have := M.2.1
  have := M.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
  have := H.integral
  have := H.smooth
  have m := slice_translations s hs base p b H.blowdown H.restricts H.exceptional
    H.axes H.frame.indices H.offsets H.relative
  exact translation_log hV T hT H.exceptional H.cartier H.classes
    H.axes (H.atlas T p r) H.basis H.points H.affine H.frame (closedPoint R)
    p b H.blowdown H.restricts H.commutes m I d negative snc
end

section
/-! Paper I, Proposition 2.6. All three assertions on one and the same marked family. -/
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

/-- Proposition 2.6, with the quantifiers of the three assertions
kept separate. A family need not be full for the first two assertions.
Only the logarithmic criterion uses the crossing and full-slice hypotheses. -/
theorem simultaneous_normal_directions :
    let H := marked_plane (ResidueField R) hV T hT
    letI := H.2.1
    letI := H.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    (∀ a, classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a)) < 0) →
    (Realizes (ResidueField R) (closedPoint R) p b I ↔
      Function.Surjective (normalArrow (ResidueField R) I ∘
        kodairaSpencer (ResidueField R) (closedPoint R) p b)) ∧
    (Realizes (ResidueField R) (closedPoint R) p b I →
    ∃ N : J → InvertibleSheaf Y, (∀ a, Nonempty ((divLine (d a)).obj ≅
      (Scheme.Modules.pullback r).obj (N a).obj)) ∧ ∃ A : ∀ a, SectionModel p (N a),
      SectionBlocks (fun a => (A a).test) (fun a => normalLength (ResidueField R) (I a)) ∧
      ∀ a, (normalLength (ResidueField R) (I a) : ℤ) =
      (Module.finrank (ResidueField R)
        (Cohomology (InvertibleSheaf.trivial (I a).subscheme).obj 1) : ℤ) -
          1 - classIntersectionNumber (ResidueField R) X (Coble.SectionCurve.divisor (d a)) (Coble.SectionCurve.divisor (d a))) ∧
    (FullMarkedSlice T p r → (∀ x, CrossingsAt (ResidueField R) I x) →
      (Function.Surjective (normalArrow (ResidueField R) I ∘
        kodairaSpencer (ResidueField R) (closedPoint R) p b) ↔
        Subsingleton (Cohomology
          (functional (logTangent (ResidueField R) I) ⊗
            differentialForms (ResidueField R) (X ↘ Spec (.of (ResidueField R))) 2) 0))) := by
  refine fun negative => ?_
  obtain ⟨e,z⟩ := plane_directions s hs base p b I d hV T hT marks negative
  exact ⟨e,z,fun H => full_slice_log s hs base p b I d hV T hT H negative⟩
end

end
end EPI.Incidence.SurfaceTrace
