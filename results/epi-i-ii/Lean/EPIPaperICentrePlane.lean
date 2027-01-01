import EPIPaperICentreParameter
import EPIPaperICentrePair

/-! On each ordinary projective chart over the complement of the ten sections, the actual second blowup has precisely the displayed two-generator centre. -/
namespace EPI.Incidence.Coble.ModifiedCentre
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

abbrev chart (K : Type u) [Field K] (i : Patch) :=
  ProjCoordinates.inclusion (PowerSeries K) (axis i)

variable [CharZero K] [IsAlgClosed K]
variable {Y : Scheme.{u}} (d : Separated W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t)
    (p : Y ⟶ (outside W).toScheme) [IsOpenImmersion p]
    (q : Y ⟶ SpecOf (Polys (PowerSeries K))) (i : Patch)
    (b : p ≫ (outside W).ι = q ≫ chart K i)

include b in
omit [CharZero K] [IsAlgClosed K] [IsOpenImmersion p] in
theorem plain_family : (p ≫ plain W) ≫ family W =
    q ≫ Copies.projection (PowerSeries K) (Polys (PowerSeries K)) := by
  rw [BlowCenter.family,← Category.assoc,Category.assoc p,plain_down,b,Category.assoc]
  exact congrArg (q ≫ ·) (ProjCoordinates.inclusion_base _ _)

include d h b in
theorem plane (V : Cover T s) :
    (alphaActualSecondCenter V t).comap (p ≫ plain W) =
      (sheaf (ModifiedChart.baseCentre (swift V i))).comap q := by
  have z := parameter h _ _ (plain_family p q i b)
  rw [← centre_sum,comap_sup,← z]
  apply on_open V h
  have u : (total V W).comap (p ≫ plain W) =
      (principal (PlaneOverlap.dehom _ i (sexticLift V))).comap q := by
    rw [total,← comap_comp,Category.assoc p,plain_down,b,comap_comp,chart,lifted_patch]
  have o : (1 : (outside W).toScheme.IdealSheafData).comap p = 1 := comap_top _
  rw [u,z,twice,comap_comp (ExceptionalWeight.weight _ _),ExceptionalWeight.away d,
    o,one_mul,← comap_sup,← comap_sup,plane_sum]

end
end EPI.Incidence.Coble.ModifiedCentre
