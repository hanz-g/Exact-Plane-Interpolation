import EPIPaperICentreColon
import EPIPaperICentreRadial

/-! The colon formula on each of the twenty moving radial charts, using the same plane sextic lift as in the global centre computation. -/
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

open MvPolynomial
variable {i : Fin 2} {B : Polys (PowerSeries K)}
variable {r : ℕ} {D : Expansion K 11} {w : Fin 2 → PowerSeries K}

theorem radius_regular (K : Type u) [Field K] (n : ℕ) :
    Saturation.Cancels ((X 0 : Polys (PowerSeries K)) ^ n) (stepOnPlane K) := by
  intro z h
  rw [stepOnPlane,parameter_iff,map_mul,map_pow,map_X] at h
  rw [stepOnPlane,parameter_iff]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (X_ne_zero _))

theorem residual_colon {A : Type u} [CommRing A] {x u h b d Q : A} (r : Saturation.Cancels x h)
    (l : Q + b * h = x * u + d * h) :
    Submodule.colon (pairIdeal Q h) (↑(Ideal.span {x}) : Set A) = pairIdeal u h :=
  colon (b:=d-b) r (by rw [sub_mul,← add_sub_assoc,← l];ring)

theorem entry_colon (V : Cover T s)
    (a : Transition V.more.affineFast D (radial w i) (X 0 ^ 2) B (X 0 ^ r)) :
    Submodule.colon
      (pairIdeal (radial w i (PlaneOverlap.dehom _ .front (sexticLift V))) (stepOnPlane K))
      (↑(Ideal.span {(X 0 : Polys (PowerSeries K)) ^ 2}) : Set (Polys (PowerSeries K))) =
        ModifiedChart.baseCentre D := by
  have b := congrArg (radial w i) (integral_base V .front)
  rw [swift,a.base,map_add,map_mul,a.parameter] at b
  exact residual_colon (radius_regular K 2) b.symm

end
end EPI.Incidence.Coble.ModifiedCentre
