import EPIPaperIEulerResidue

/-! Both actual field-valued fibres use the same Betti function on the marked formal base. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open BiranII.NativeFormalTraitResidueBetti
open BiranII.NativeFlatFiberComparison (betti chi)
open TauCeti.AlgebraicGeometry.Scheme.Modules

open EPI.Incidence.Coble.Normal
variable [X.Over (Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]

theorem closed_rank [Y.Over (Spec (.of K))] {g : Y ⟶ X}
    (h : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (ofRing PowerSeries.constantCoeff)) (n : ℕ) :
    Module.finrank K (Cohomology (O Y) n) = betti (O X) (IsLocalRing.closedPoint (PowerSeries K)) n := by
  obtain ⟨e,he⟩ := actual_powerSeries_constantCoeff_residue_ringEquiv K
  refine residue_rank _ e.symm.toRingHom ?_ h n
  rw [← he]
  ext x
  exact e.symm_apply_apply _

theorem geometric_rank [Y.Over (Spec (.of (Geometric K)))] {g : Y ⟶ X}
    (h : IsPullback g (Y ↘ Spec (.of (Geometric K))) (X ↘ Spec (.of (PowerSeries K)))
      (ofRing (genericMap K))) (n : ℕ) :
    Module.finrank (Geometric K) (Cohomology (O Y) n) =
      betti (O X) (⊥ : PrimeSpectrum (PowerSeries K)) n := by
  obtain ⟨e,he⟩ := actual_powerSeries_fraction_residue_ringEquiv K
  refine residue_rank _ ((algebraMap (Laurent K) (Geometric K)).comp e.symm.toRingHom) ?_ h n
  rw [← he]
  ext x
  exact congrArg (algebraMap (Laurent K) (Geometric K)) (e.symm_apply_apply _)

end
end EPI.Incidence.Coble.CurveEuler
