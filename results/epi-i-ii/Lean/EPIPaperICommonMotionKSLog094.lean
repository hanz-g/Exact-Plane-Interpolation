import EPIPaperICommonMotionPlaneVanishing094
import EPIPaperICommonMotionOneFamily094
import EPIPaperICommonMotionProjectiveFrame094
import EPIPaperICommonTraceLogCanonical094

/-! I 2.6. Unobstructedness, Kodaira-Spencer surjectivity and the logarithmic test on a full marked slice. -/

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
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow

section
/-! Paper I, Proposition 2.6. Surjectivity of the actual marked Kodaira-Spencer map. -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  (E : Fin n → X.IdealSheafData) [HasBiproduct (branches E)] [HasBiproduct (slots E)]
  [∀ i, IsIntegral (E i).subscheme]
  [∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of K))]
  (h : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (h i) =
    totalClass (line K V) T 0 (-Pi.single i 1))
  (a : axesOn E (baseForms K T.toBase)) (B : BlowupAtlas K T.toBase E a)
  (L : Module.Basis (Fin 3) K V) (q : Fin n → Fin 3 → K)
  (A : AffineCentres L T.toBase E a q) (F : Frame.Marking K q)
  [X.IsProjectiveOver K] [Smooth (X ↘ Spec (.of K))]
  {S : Scheme.{u}} [S.Over (Spec (.of K))] (s : Spec (.of K) ⟶ S)
  (p : Y ⟶ S) [Smooth p] {r : X ⟶ Y} (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (G : Y ⟶ Proj (homogeneousSubmodule K V))
  (hg : r ≫ G = T.toBase)
  (hG : G ≫ (Proj (homogeneousSubmodule K V)) ↘ Spec (.of K) = p ≫ S ↘ Spec (.of K))
  (m : hasTranslations K s p b G hg E a F.indices)

include hV hT cl B A hG m

/-- Projectivities and translations on the same ordered blowup give
all first-order abstract deformations. No Kodaira-Spencer hypothesis. -/
theorem marked_KS :
    Subsingleton (Cohomology (tangent K X) 2) ∧
      Function.Surjective (kodairaSpencer K s p b) := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K L
  have := SmoothOfRelativeDimension.smooth 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K))
  have : ∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K)) := by
    intro i
    have := SmoothOfRelativeDimension.smooth 1 ((E i).subscheme ↘ Spec (.of K))
    exact smooth_integral _
  obtain ⟨h₂,h₁⟩ := marked_plane_motion hV T hT E h cl a B
  have field := adjust_frame L T.toBase E a q A F
  exact ⟨h₂,h₁ (directedRow K s p b) (directed_motion K s p b G hg E a F.indices hG m field)⟩
end

section
/-! Paper I, Proposition 2.6. Logarithmic criterion on the same full slice. -/
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  (E : Fin n → X.IdealSheafData) [HasBiproduct (branches E)] [HasBiproduct (slots E)]
  [∀ i, IsIntegral (E i).subscheme]
  [∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of K))]
  (h : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (h i) =
    totalClass (line K V) T 0 (-Pi.single i 1))
  (a : axesOn E (baseForms K T.toBase)) (B : BlowupAtlas K T.toBase E a)
  (L : Module.Basis (Fin 3) K V) (q : Fin n → Fin 3 → K)
  (A : AffineCentres L T.toBase E a q) (F : Frame.Marking K q)
  [X.IsProjectiveOver K] [Smooth (X ↘ Spec (.of K))]
  {S : Scheme.{u}} [S.Over (Spec (.of K))] (s : Spec (.of K) ⟶ S)
  (p : Y ⟶ S) [Smooth p] {r : X ⟶ Y} (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (G : Y ⟶ Proj (homogeneousSubmodule K V))
  (hg : r ≫ G = T.toBase)
  (hG : G ≫ (Proj (homogeneousSubmodule K V)) ↘ Spec (.of K) = p ≫ S ↘ Spec (.of K))
  (m : hasTranslations K s p b G hg E a F.indices)
  {J : Type*} [Fintype J] (C : J → X.IdealSheafData)
  [∀ a, IsIntegral (C a).subscheme]
  [∀ a, SmoothOfRelativeDimension 1 ((C a).subscheme ↘ Spec (.of K))]
  (d : ∀ a, (C a).IsEffectiveCartier)
  (negative : ∀ a, classIntersectionNumber K X
    (EPI.Incidence.Coble.SectionCurve.divisor (d a))
    (EPI.Incidence.Coble.SectionCurve.divisor (d a)) < 0)
include hV hT cl B A hG m negative

/-- Logarithmic criterion for the full marked slice in translation
coordinates. The same family is used in the arrow of (2.2). -/
theorem translation_log (snc : ∀ x, CrossingsAt K C x) :
    Function.Surjective (normalArrow K C ∘ kodairaSpencer K s p b) ↔
      Subsingleton (Cohomology (functional (logTangent K C) ⊗
        differentialForms K (X ↘ Spec (.of K)) 2) 0) := by
  obtain ⟨h₂,surj⟩ := marked_KS hV T hT E h cl a B L q A F s p b G hg hG m
  exact logarithmic_test hV T hT s p b C d negative snc h₂ surj
end

end
end EPI.Incidence.SurfaceTrace
