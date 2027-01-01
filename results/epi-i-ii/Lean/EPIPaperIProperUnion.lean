import EPIPaperIOldComponents

/-! Read the old part of each strict transform in the ambient modification as kernels of the actual projective lines. -/
namespace EPI.Incidence.Coble.SpecialUnion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
variable [CharZero K] [IsAlgClosed K]
variable {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ BlowCenter.Surface W}
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t} (o : Old a h)

open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ModifiedCentre (branch)

abbrev oldIdeal (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  (alphaActualSecondOldLift a h).ker

include o

theorem swift_old :
    swiftStrict V t ⊔ oldIdeal a h = ⨅ j, (swiftPiece a h j).ker := by
  have := alpha_actual_old_lift_closed a h
  rw [oldIdeal,← map_comap_of_isClosedImmersion,o.decompose,(map_gc _).u_iInf]
  refine iInf_congr fun j => ?_
  rw [← param_kernel h.apart,map_ker]

theorem gentle_old :
    gentleStrict V t ⊔ oldIdeal a h = (gentlePiece a h).ker := by
  have := alpha_actual_old_lift_closed a h
  rw [oldIdeal,← map_comap_of_isClosedImmersion,o.2,← direction_kernel h.apart,map_ker]

theorem regular :
    (swiftStrict V t ⊔ oldIdeal a h).colon (alphaActualSecondExceptionalIdeal V t) =
        swiftStrict V t ⊔ oldIdeal a h ∧
    (gentleStrict V t ⊔ oldIdeal a h).colon (alphaActualSecondExceptionalIdeal V t) =
        gentleStrict V t ⊔ oldIdeal a h := by
  rw [swift_old o,gentle_old o,iInf_colon]
  constructor
  · refine iInf_congr fun j => ker_colon _ ?_
    rw [swiftPiece,comap_comp,alpha_actual_second_seam_ideal]
    exact param_regular V h.apart j
  apply ker_colon
  rw [gentlePiece,comap_comp,alpha_actual_second_seam_ideal]
  exact two V h.apart 0

end
end EPI.Incidence.Coble.SpecialUnion
