import EPIPaperIModifiedTotals

/-! The pullback to the old surface is a product of reduced component ideals with no contribution left from the seam. No cancellation at the level of support is used. -/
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

open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}

variable [CharZero K] [IsAlgClosed K]
variable (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t)

def Old (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t) : Prop :=
  (swiftStrict V t).comap (alphaActualSecondOldLift a h) = oldLine e * remaining e ∧
    (gentleStrict V t).comap (alphaActualSecondOldLift a h) =
      ExceptionalWeight.point (specialList e) 0

theorem old_components
    (f : (fastIdeal V W).comap t = oldLine e * center V ^ 11 * remaining e)
    (s : (slowIdeal V W).comap t = center V * ExceptionalWeight.point (specialList e) 0) :
    Old a h := by
  have i := alpha_actual_old_lift_over_first a h
  have j := alpha_actual_second_seam_ideal a h
  obtain ⟨b,c⟩ := totals a h
  constructor
  · apply (TauCeti.isEffectiveCartier_pow a.central.sextic 11).mul_left_cancel
    have l := congrArg (fun D => Scheme.IdealSheafData.comap D (alphaActualSecondOldLift a h)) b
    rw [← comap_comp,i,f,comap_mul,comap_pow,j,mul_comm (oldLine e),mul_assoc] at l
    exact l.symm
  apply a.central.sextic.mul_left_cancel
  have l := congrArg (fun D => Scheme.IdealSheafData.comap D (alphaActualSecondOldLift a h)) c
  rw [← comap_comp,i,s,comap_mul (alphaActualSecondExceptionalIdeal V t),j] at l
  exact l.symm

end
end EPI.Incidence.Coble.ModifiedCentre
