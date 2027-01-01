import EPIPaperILineCartier

/-! The actual strict transform of the coordinate line, with its map to the original plane and the pullback of each exceptional ideal. -/
namespace EPI.Incidence.Coble.StrictLine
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

variable (d : Separated (specialList e))

def lifted : space K 1 ⟶ BlowBase.central e :=
  (model K).hom ≫ (centre (specialList e)).blowupLift (embed K) (line_cartier d)

instance lifted_closed : IsClosedImmersion (lifted d) := by
  have h := (centre (specialList e)).isClosedImmersion_blowupLift (embed K) (line_cartier d)
  unfold lifted
  infer_instance

theorem lifted_kernel : (lifted d).ker = oldLine e := by
  rw [lifted,Scheme.Hom.ker_comp_of_isIso,ker_blowupLift]
  rfl

theorem lifted_down : lifted d ≫ down (specialList e) = coordinate K := by
  rw [lifted,Category.assoc,down,blowupLift_blowupToBase]
  rfl

theorem lifted_ground : lifted d ≫ family (specialList e) = ProjCoordinates.ground K 1 := by
  rw [BlowCenter.family,← Category.assoc,lifted_down,coordinate_ground]

theorem first_mark : (ExceptionalWeight.point (specialList e) 0).comap (lifted d) =
    (MarkLine.rationalAt 0 (0 : K)).ker := by
  rw [ExceptionalWeight.point,← comap_comp,lifted_down,← origin_on,ProjectiveMarks.pull_kernel]

theorem other_mark (j : Ten) (n : j ≠ 0) :
    (ExceptionalWeight.point (specialList e) j).comap (lifted d) = 1 := by
  rw [ExceptionalWeight.point,← comap_comp,lifted_down,one_eq_top,← ModifiedCentre.misses_iff,
    coordinate_kernel,sup_comm]
  exact ModifiedCentre.misses_mark e j n

theorem weights (m : Ten → ℕ) :
    (ExceptionalWeight.weight (specialList e) m).comap (lifted d) =
      (MarkLine.rationalAt 0 (0 : K)).ker ^ m 0 := by
  rw [ExceptionalWeight.weight,comap_prod,Finset.prod_eq_single 0]
  · rw [comap_pow,first_mark]
  · intro j _ n
    rw [comap_pow,other_mark d _ n,one_pow]
  simp

end
end EPI.Incidence.Coble.StrictLine
