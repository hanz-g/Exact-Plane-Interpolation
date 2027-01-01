import EPIPaperIEulerPropagate
import EPIPaperIEulerTrait

/-! Literal closed and geometric generic fibre comparison for the structure sheaf of a proper flat family. -/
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

theorem trait_value [Flat (X ↘ Spec (.of (PowerSeries K)))]
    [Y.Over (Spec (.of K))] [Z.Over (Spec (.of (Geometric K)))] {l : Y ⟶ X} {g : Z ⟶ X}
    (c : IsPullback l (Y ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (ofRing PowerSeries.constantCoeff))
    (h : IsPullback g (Z ↘ Spec (.of (Geometric K))) (X ↘ Spec (.of (PowerSeries K)))
      (ofRing (genericMap K))) {a : ℤ} (w : Value K (O Y) 2 a) :
    Value (Geometric K) (O Z) 2 a := by
  have r := ((ranks_iff (closed_rank c)).mp w).2
  have : IsProper (Z ↘ Spec (.of (Geometric K))) :=
    MorphismProperty.of_isPullback (P:=@IsProper) h inferInstance
  exact (ranks_iff (geometric_rank h)).mpr
    ⟨finite_cohomology_of_isProper _ _,Ranks.propagate (L:=InvertibleSheaf.trivial X) r _⟩

end
end EPI.Incidence.Coble.CurveEuler
