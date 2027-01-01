import EPIPaperICartierSeam

/-! Every old component on the second blowup has a projective parametrization on which the exceptional divisor stays Cartier. -/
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

abbrev direction (d : Separated (specialList e)) (j : Ten) :=
  directionMap d (chooseAll d) j

def parametrization (d : Separated (specialList e)) (j : Ten) : space K 1 ⟶ BlowBase.central e :=
  if j = 0 then StrictLine.lifted d else direction d j

omit [CharZero K] [IsAlgClosed K] in
theorem direction_kernel (d : Separated (specialList e)) (j : Ten) :
    (direction d j).ker = ExceptionalWeight.point (specialList e) j := by
  rw [direction,directionMap,Scheme.Hom.ker_comp_of_isIso,MarkLine.incl,ker_subschemeι]

omit [CharZero K] [IsAlgClosed K] in
theorem param_kernel (d : Separated (specialList e)) (j : Ten) :
    (parametrization d j).ker = ModifiedCentre.branch e j := by
  unfold parametrization ModifiedCentre.branch
  split
  · exact StrictLine.lifted_kernel d
  exact direction_kernel d j

theorem param_regular (V : Cover T s) (d : Separated (specialList e)) (j : Ten) :
    ((center V).comap (parametrization d j)).IsEffectiveCartier := by
  unfold parametrization
  split
  · exact four V d
  exact two V d j

abbrev swiftPiece (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) (j : Ten) :=
  parametrization h.apart j ≫ alphaActualSecondOldLift a h

abbrev gentlePiece (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :=
  direction h.apart 0 ≫ alphaActualSecondOldLift a h

theorem embeddings (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (∀ j, IsClosedImmersion (swiftPiece a h j)) ∧ IsClosedImmersion (gentlePiece a h) := by
  have := alpha_actual_old_lift_closed a h
  constructor
  · intro j
    unfold swiftPiece parametrization direction directionMap
    split
    · have := StrictLine.lifted_closed h.apart
      infer_instance
    infer_instance
  unfold gentlePiece direction directionMap
  infer_instance

end
end EPI.Incidence.Coble.SpecialUnion
