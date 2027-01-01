import EPIPaperICentreLift

/-! The two-generator plane ideal does not depend on the lift of the reduced member. -/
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

theorem pair_sum {A : Type u} [CommRing A] (x y : A) :
    principal x ⊔ principal y = sheaf (pairIdeal x y) := by
  rw [principal,principal,← Crossing.sheaf_sup,pairIdeal,← Ideal.span_union,Set.singleton_union]

theorem modulo {A : Type u} [CommRing A] (x y b : A) :
    principal (x + b * y) ⊔ principal y = principal x ⊔ principal y := by
  rw [pair_sum,pair_sum,pairIdeal,pairIdeal,mul_comm b,Ideal.span_pair_add_right_mul]

variable {m : ℕ} (S : Expansion K m)
theorem centre_sum :
    principal S.base ⊔ principal (stepOnPlane K) = sheaf (ModifiedChart.baseCentre S) :=
  pair_sum _ _

theorem plane_sum (V : Cover T s) (i : Patch) :
    principal (PlaneOverlap.dehom _ i (sexticLift V)) ⊔ principal (stepOnPlane K) =
      principal (swift V i).base ⊔ principal (stepOnPlane K) := by
  rw [integral_base V i]
  exact (modulo _ _ _).symm

end
end EPI.Incidence.Coble.ModifiedCentre
