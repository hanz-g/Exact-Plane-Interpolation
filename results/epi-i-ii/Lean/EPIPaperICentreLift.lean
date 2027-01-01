import EPIPaperICentreCancellation

/-! One homogeneous lift of the plane sextic computes the second centre on every open. The argument uses the global exceptional square only on the closed fibre. -/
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
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

theorem degree (V : Cover T s) : (sexticLift V).IsHomogeneous 6 := ValuedArc.form_degree ..

def lifted (V : Cover T s) : (ProjectiveMarks.Plane (PowerSeries K)).IdealSheafData :=
  Hypersurface.ideal (degree V)

theorem lifted_patch (V : Cover T s) (i : Patch) :
    (lifted V).comap (ProjCoordinates.inclusion _ (axis i)) =
      principal (PlaneOverlap.dehom _ i (sexticLift V)) := by
  rw [lifted,Hypersurface.restrict,Hypersurface.localIdeal,MovingForm.same_read]

abbrev total (V : Cover T s) (W : Ten → Fin 2 → PowerSeries K) := (lifted V).comap (down W)
abbrev twice (W : Ten → Fin 2 → PowerSeries K) := ExceptionalWeight.weight W (ordersOf J)

variable [CharZero K] [IsAlgClosed K]

theorem comparison (V : Cover T s) (h : Over W PowerSeries.constantCoeff (specialList e) t) :
    (total V W).comap t = (twice W).comap t * (alphaActualSecondCenter V t).comap t := by
  have c : (lifted V).comap (planeMap PowerSeries.constantCoeff) = sextic V :=
    MovingForm.specialization _ _ _ (special_lift V)
  rw [total,← comap_comp,← h.plane.w,comap_comp,c,twice,
    weight_change _ t h.plane.w.symm h.marks,alpha_actual_second_center_comap_old h]
  exact center_factor V h.apart

theorem on_open {Y : Scheme.{u}} (V : Cover T s) (h : Over W PowerSeries.constantCoeff (specialList e) t)
    (p : Y ⟶ Surface W) [Flat p] (G : Y.IdealSheafData)
    (a : (total V W).comap p ⊔ t.ker.comap p = (twice W).comap p * G ⊔ t.ker.comap p) :
    (alphaActualSecondCenter V t).comap p = G ⊔ t.ker.comap p := by
  have := alpha_actual_old_fibre_closed h
  refine recover (A:=twice W) (C:=alphaActualSecondCenter V t) (F:=total V W) t p G ?_ (Scheme.Hom.le_ker_comp (center V).subschemeι t) (comparison V h) a
  rw [twice,weight_change _ t h.plane.w.symm h.marks]
  exact ExceptionalWeight.cartier h.apart _

end
end EPI.Incidence.Coble.ModifiedCentre
