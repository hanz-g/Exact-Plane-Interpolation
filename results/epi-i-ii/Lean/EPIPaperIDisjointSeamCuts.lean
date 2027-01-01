import EPIPaperIActualSeamPoints

/-! There is no common seam point of the two modified curves. In particular their old meeting at the marked direction does not create a simultaneous node. -/
namespace EPI.Incidence.Coble.OldNodes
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

omit [CharZero K] [IsAlgClosed K] in
theorem no_origin (e : FieldOfDefinition →+* K) :
    (MarkLine.rationalAt 0 (0 : K)).ker ⊔ StrictLine.four e = ⊤ := by
  rw [StrictLine.four_product]
  apply away_product
  intro j
  rw [sup_comm,ModifiedCentre.misses_iff,MarkLine.evaluation]
  apply ModifiedCentre.unit_ideal
  apply isUnit_iff_ne_zero.mpr
  simpa [wedge,PlaneBlowup.ray] using (show boundary (Marked.point e) j 1 ≠ 0 from (opens e).line j)

theorem clean (V : Cover T s) (d : Separated (specialList e)) :
    (ExceptionalWeight.point (specialList e) 0).comap (center V).subschemeι ⊔ factor V 0 = ⊤ := by
  rw [line_factor,← comap_sup,← ModifiedCentre.misses_iff,ker_subschemeι,
    sup_assoc,sup_comm (oldLine e),← sup_assoc,← StrictLine.lifted_kernel d,
    ModifiedCentre.misses_iff,comap_sup,StrictLine.first_mark,StrictLine.strict_four]
  exact no_origin e

theorem all_clean (V : Cover T s) (d : Separated (specialList e)) :
    (ExceptionalWeight.point (specialList e) 0).comap (center V).subschemeι ⊔
      (∏ j, factor V j) = ⊤ := by
  apply away_product
  intro j
  by_cases h : j = 0
  · subst j
    exact clean V d
  rw [factor,ModifiedCentre.branch,ite_eq_right h,← comap_sup,ModifiedCentre.disjoint_points d (Ne.symm h),
    comap_top]

include o in
theorem mutually_disjoint :
    Disjoint ((swiftStrict V t).comap (seam a h)).support
      ((gentleStrict V t).comap (seam a h)).support := by
  rw [← sup_eq_top_iff_disjoint_support,o.seam_ideals.1,o.seam_ideals.2,sup_comm]
  exact all_clean V h.apart

end
end EPI.Incidence.Coble.OldNodes
