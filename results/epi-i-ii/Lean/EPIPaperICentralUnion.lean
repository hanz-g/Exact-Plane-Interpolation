import EPIPaperIProperUnion

/-! The central fibres in the actual modification are scheme-theoretic unions, without a hidden thickening where they meet. -/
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

abbrev special (V : Cover T s) (t : BlowBase.central e ⟶ BlowCenter.Surface W) :=
  t.ker.comap (alphaActualSecondProjection V t)

abbrev swiftBridge (V : Cover T s) (t : BlowBase.central e ⟶ BlowCenter.Surface W) :=
  swiftStrict V t ⊔ alphaActualSecondExceptionalIdeal V t

abbrev gentleBridge (V : Cover T s) (t : BlowBase.central e ⟶ BlowCenter.Surface W) :=
  gentleStrict V t ⊔ alphaActualSecondExceptionalIdeal V t

include o in
theorem fibres :
    swiftStrict V t ⊔ special V t =
        (⨅ j, (swiftPiece a h j).ker) ⊓ swiftBridge V t ∧
    gentleStrict V t ⊔ special V t =
        (gentlePiece a h).ker ⊓ gentleBridge V t := by
  have : Flat (BlowCenter.family W) := RadialChart.flat_surface (ProjectiveMarks.lifted a.family.changes)
  have p : special V t = oldIdeal a h * alphaActualSecondExceptionalIdeal V t :=
    (alpha_actual_second_total_coefficient_ideal_product a h).symm
  have c : (alphaActualSecondExceptionalIdeal V t).IsEffectiveCartier :=
    (alphaActualSecondCenter V t).isEffectiveCartier_comap_blowupToBase
  rw [p,← swift_old o,← gentle_old o]
  exact ⟨(cut (regular o).1 c).symm,(cut (regular o).2 c).symm⟩

end
end EPI.Incidence.Coble.SpecialUnion
