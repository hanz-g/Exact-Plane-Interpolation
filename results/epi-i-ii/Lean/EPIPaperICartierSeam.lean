import EPIPaperISpecialUnion

/-! The seam cuts every old component regularly, directly from the linear factors on its projective parametrization. -/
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

omit [CharZero K] [IsAlgClosed K] in
theorem linear_cartier {u : Fin 2 → K} (n : u ≠ 0) : (linear u).IsEffectiveCartier := by
  obtain ⟨i,z,m⟩ := ray_cover n
  rw [MarkLine.represented i m]
  exact StrictLine.point_cartier _ _

theorem two (V : Cover T s) (d : Separated (specialList e)) (j : Ten) :
    ((center V).comap (directionMap d (chooseAll d) j)).IsEffectiveCartier := by
  rw [MarkLine.center_two]
  exact TauCeti.isEffectiveCartier_mul
    (linear_cartier (vector_nonzero (tangent_det e j) _))
    (linear_cartier (vector_nonzero (tangent_det e j) _))

theorem four (V : Cover T s) (d : Separated (specialList e)) :
    ((center V).comap (StrictLine.lifted d)).IsEffectiveCartier := by
  rw [StrictLine.strict_four,StrictLine.four_product]
  apply TauCeti.isEffectiveCartier_prod
  intro i _
  rw [StrictLine.contact_ideal]
  exact StrictLine.point_cartier _ _

end
end EPI.Incidence.Coble.SpecialUnion
