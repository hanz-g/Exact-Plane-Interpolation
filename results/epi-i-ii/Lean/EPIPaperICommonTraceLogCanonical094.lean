import EPIPaperICommonTracePlaneCanonical094
import EPIPaperICommonTracePlaneLog094

/-! I 2.6. Trace and log test with the actual differential sheaves. -/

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
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower

section
/-! Paper I, Proposition 2.6. Top-degree Serre duality with the bundle of differential forms. -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]


include hV hT in
/-- The canonical bundle is the actual bundle of differential forms
of degree two. The same trace works simultaneously for all F. -/
theorem canonical_trace :
    ∃ t : Module.Dual K (Cohomology (X.canonicalBundle K 2).obj 2), t ≠ 0 ∧
    ∀ F : X.Modules, F.IsQuasicoherent → F.IsFiniteType → Function.Bijective (pairing t F) :=
  plane_duality hV T hT (canonical_total hV T hT)

include hV hT in
theorem canonical_forms (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Subsingleton (Cohomology F 2) ↔
      Subsingleton (Cohomology (functional F ⊗ differentialForms K (X ↘ Spec (.of K)) 2) 0) := by
  have h := plane_forms hV T hT (canonical_total hV T hT) F
  rwa [Scheme.canonicalBundle_obj] at h
end

section
/-! Paper I, Proposition 2.6. Actual logarithmic forms and equation (2.2). -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  [X.IsProjectiveOver K] [Smooth (X ↘ Spec (.of K))]
  {S Y : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) (p : Y ⟶ S) [Smooth p] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of K)) p s)
  {J : Type*} [Fintype J] (C : J → X.IdealSheafData)
  [∀ a, IsIntegral (C a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((C a).subscheme ↘ Spec (.of K))]
  (d : ∀ a, (C a).IsEffectiveCartier)
  (negative : ∀ a, classIntersectionNumber K X
    (EPI.Incidence.Coble.SectionCurve.divisor (d a))
    (EPI.Incidence.Coble.SectionCurve.divisor (d a)) < 0)
include hV hT negative

/-- The remaining geometric inputs are only about the ambient
family. No cohomology, Picard or duality comparison is an extra input. -/
theorem logarithmic_test (snc : ∀ x, CrossingsAt K C x)
    (h₂ : Subsingleton (Cohomology (tangent K X) 2))
    (surj : Function.Surjective (kodairaSpencer K s p b)) :
    Function.Surjective (normalArrow K C ∘ kodairaSpencer K s p b) ↔
      Subsingleton (Cohomology (functional (logTangent K C) ⊗
        differentialForms K (X ↘ Spec (.of K)) 2) 0) := by
  have := (marked_plane K hV T hT).2.2.1
  have := coherent_log (K:=K) C d
  exact (negative_2_2 K s p b C d negative).symm.trans
    ((negative_log K s p b C d negative snc h₂ surj).trans
      (canonical_forms hV T hT (logTangent K C)))
end

end
end EPI.Incidence.SurfaceTrace
