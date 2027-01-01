import EPIPaperICentreLift

/-! The kernel of the special fibre on any of the plane and radial charts is exactly the base parameter, scheme-theoretically. -/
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

theorem special_kernel (K : Type u) [Field K] :
    (PlaneBase.ofRing (PowerSeries.constantCoeff (R:=K))).ker =
      principal (PowerSeries.X : PowerSeries K) := by
  have e : (PowerSeries.constantCoeff : PowerSeries K →+* K).ker =
      Ideal.span {PowerSeries.X} :=
    ModifiedChart.write_kernel _ _ (fun _ => PowerSeries.X_dvd_iff.symm)
  rw [PlaneBase.ofRing,Scheme.Hom.ker_Spec_map,Hypersurface.principal,← e]
  rfl

theorem parameter {Y : Scheme.{u}} (h : Over W PowerSeries.constantCoeff (specialList e) t)
    (p : Y ⟶ Surface W) (q : Y ⟶ SpecOf (Polys (PowerSeries K)))
    (a : p ≫ family W = q ≫ Copies.projection (PowerSeries K) (Polys (PowerSeries K))) :
    t.ker.comap p = (principal (stepOnPlane K)).comap q := by
  have : IsClosedImmersion (PlaneBase.ofRing (PowerSeries.constantCoeff (R:=K))) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  rw [ker_eq_comap_of_isPullback _ h.square,special_kernel,← comap_comp,a,comap_comp,
    Copies.projection,Hypersurface.pull]
  rfl

end
end EPI.Incidence.Coble.ModifiedCentre
