import EPIPaperIActualFourPoints

/-! Identify the binary factors on the ten exceptionals directly with the old and first direction vectors used by the fast and slow contact classifiers. -/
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
variable [CharZero K] [IsAlgClosed K]
variable (d : Separated (specialList e))

theorem by_vectors (V : Cover T s) (j : Ten) (u : Bool → Fin 2 → K)
    (w : wedge (u false) (u true) ≠ 0)
    (r : ∀ b, eval (u b) (top 2 (shift (site (Marked.point e) j) (affine V.equation))) = 0) :
    (center V).comap (directionMap d (chooseAll d) j) = linear (u false) * linear (u true) := by
  have a : ExactOrder (site (Marked.point e) j) (affine V.equation) 2 :=
    (affine_sextic e V.sextic).1.order j
  exact (MarkLine.initial_form (w:=site (Marked.point e)) d (chooseAll d) j
    (FiberEquation.read V.sextic.degree) a).trans (MarkLine.split _ a.initial (r _) (r _) w)

theorem swift (V : Cover T s) (r : Fin 9) :
    (center V).comap (directionMap d (chooseAll d) (indexOf r)) =
      linear (oldVector e r false) * linear (oldVector e r true) := by
  apply by_vectors d V _ _ (old_separated e r)
  intro b
  have h : affine V.equation ∈ markedIdeal (site (Marked.point e) (indexOf r)) ^ 2 :=
    ((affine_sextic e V.sextic).1.order _).1
  exact (FastContacts.divides e r b).tangent V.sextic h (Cusp.prime (Marked.point e) (r,b)).ne_zero
    (vanish_self (Cusp.spot (Marked.point e) (r,b))) (chart_at e (r,b))

theorem gentle (V : Cover T s) :
    (center V).comap (directionMap d (chooseAll d) 0) =
      linear (SlowContacts.endVector (Marked.point e) false) *
        linear (SlowContacts.endVector (Marked.point e) true) := by
  apply by_vectors d V _ _ (SlowContacts.separated (opens e))
  intro b
  rw [first_site]
  exact SlowContacts.end_on_cone (Seam.node e V.sextic) b

end
end EPI.Incidence.Coble.OldNodes
