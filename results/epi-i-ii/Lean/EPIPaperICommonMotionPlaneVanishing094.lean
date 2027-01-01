import EPIPaperICommonMotionGlobalSequence094
import EPIPaperICommonMotionExceptionalCohomology094
import EPIPaperICommonMotionGlobalBoundary094

/-! I 2.6. Marked plane unobstructedness and the global motion criterion. -/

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
/-! Paper I, Proposition 2.6. Vanishing of the surface obstruction group and the remaining motion criterion. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [GeometricallyIntegral (X ↘ Spec (.of K))]
  [Y.Over (Spec (.of K))] (π : X ⟶ Y) [π.IsOver (Spec (.of K))]
  {ι : Type*} [Fintype ι] (P : PlaneData K ι X) (dim : topologicalKrullDim X ≤ 2)
  (ac : Acyclic X) (E : ι → X.IdealSheafData)
  [HasBiproduct (branches E)] [HasBiproduct (slots E)]
  [∀ i, IsIntegral (E i).subscheme]
  [∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of K))]
  [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]
  (h : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (h i) = signedClass P 0 (-Pi.single i 1))
  (a : axesOn E (baseForms K π)) (B : BlowupAtlas K π E a)
  [(baseForms K π).IsFinitePresentation] [(X.relativeDifferentials K).IsFinitePresentation]
  [∀ i, ((Scheme.Modules.pullback (E i).subschemeι).obj (baseForms K π)).IsFinitePresentation]
  (fields : ∀ d : ℕ, Subsingleton (Cohomology (functional (baseForms K π)) (d+1)))

include dim ac cl B fields

theorem charted_H2 : Subsingleton (Cohomology (tangent K X) 2) := by
  have log := exceptional_log_sequence K π E a B h
  have e := (remove_exceptional P dim ac E h cl log).2.2
  obtain ⟨z,t⟩ := velocity_sequence K π E a B h
  exact field_H2 (logSequence K E).f (fieldMap K π) (sample E a) z t e
    (fields 1) (motion_H1 K E P dim ac h cl)

theorem charted_KS {σ : Type*} (D : σ → ExtRow (tangent K X) (unitLine X))
    (mv : ∀ v : unitLine X ⟶ ⨁ (slots E), ∃ (s : σ)
      (f : (D s).E ⟶ functional (baseForms K π))
      (w : unitLine X ⟶ functional (baseForms K π)),
      (D s).i ≫ f = fieldMap K π ∧ chartMotions (fieldMap K π) (sample E a) (D s) f w v) :
    Function.Surjective (fun s => boundaryOne (D s)) := by
  have log := exceptional_log_sequence K π E a B h
  have e := remove_exceptional P dim ac E h cl log
  obtain ⟨z,t⟩ := velocity_sequence K π E a B h
  exact (@plane_motion_criterion X (tangent K X) (functional (baseForms K π))
    (logTangent K E) (⨁ (slots E)) (logSequence K E).f (fieldMap K π)
    (fieldMap_mono K π E a B) (sample E a) z t
    e.1 e.2.2 fields (motion_H1 K E P dim ac h cl) σ D mv).1
end

section
/-! Paper I, Proposition 2.6. Unobstructedness of the marked plane blowup. -/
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

include hV hT cl B

/-- The obstruction in degree two vanishes for the marked blowup.
The remaining check for a family concerns only the first-order chart
formula and the global frame adjustment. -/
theorem marked_plane_motion :
    Subsingleton (Cohomology (tangent K X) 2) ∧
    ∀ {σ : Type*} (D : σ → ExtRow (tangent K X) (unitLine X)),
      (∀ v : unitLine X ⟶ ⨁ (slots E), ∃ (s : σ)
        (f : (D s).E ⟶ functional (baseForms K T.toBase))
        (w : unitLine X ⟶ functional (baseForms K T.toBase)),
        (D s).i ≫ f = fieldMap K T.toBase ∧
          chartMotions (fieldMap K T.toBase) (sample E a) (D s) f w v) →
      Function.Surjective (fun s => boundaryOne (D s)) := by
  obtain ⟨i,j,s,P,m⟩ := marked_plane K hV T hT
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have := smooth_integral (X ↘ Spec (.of K))
  have : ∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K)) := by
    intro k
    have := SmoothOfRelativeDimension.smooth 1 ((E k).subscheme ↘ Spec (.of K))
    exact smooth_integral _
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of K)) (n:=2)
  have ac := tower_acyclic K hV T hT
  have c : ∀ k, Coble.SectionCurve.divisor (h k) = signedClass P 0
      (-@Pi.single (Fin n) (fun _ => ℤ) _ (fun _ _ => Classical.propDecidable _) k 1) := by
    rw [Subsingleton.elim (α := DecidableEq (Fin n))
      (fun _ _ => Classical.propDecidable _) (inferInstance : DecidableEq (Fin n))]
    exact fun k => (cl k).trans (m _ _).symm
  have F := plane_fields T hT hV
  exact ⟨charted_H2 T.toBase P dim.le ac E h c a B F,
    fun D => charted_KS T.toBase P dim.le ac E h c a B F D⟩
end

end
end EPI.Incidence.SurfaceTrace
