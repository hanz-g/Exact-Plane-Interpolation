import EPIPaperICentrePlane
import EPIPaperICentreRadial

/-! The two divisors determine compatible presentations on the same open. Both presentations restrict to the very same open of the second blowup. -/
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

open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}

structure Presentation (V : Cover T s) (t : central e ⟶ BlowCenter.Surface W)
    (p : Y ⟶ BlowCenter.Surface W) (q : Y ⟶ SpecOf (Polys (PowerSeries K)))
    (F : Expansion K 11) (E : Expansion K 1) : Prop where
  left : IsOpenImmersion p
  right : IsOpenImmersion q
  time : p ≫ BlowCenter.family W = q ≫ Copies.projection (PowerSeries K) (Polys (PowerSeries K))
  both : Two F E
  centre : (alphaActualSecondCenter V t).comap p = (sheaf (baseCentre F)).comap q
  fast : (fastIdeal V W).comap p = (principal (whole F)).comap q
  slow : (slowIdeal V W).comap p = (principal (whole E)).comap q

theorem Presentation.other (a : Presentation V t p q F E) :
    (alphaActualSecondCenter V t).comap p = (sheaf (baseCentre E)).comap q := by
  rw [a.centre,baseCentre,baseCentre,a.both.same]

def Realized (I D : (BlowCenter.Surface W).IdealSheafData) {m : ℕ}
    (S : Expansion K m) (p : Y ⟶ BlowCenter.Surface W) (q : Y ⟶ SpecOf (Polys (PowerSeries K))) :=
  ∃ (r : Roof I (baseCentre S) p q) (l : Square S .old) (b : Square S .bridge),
    Matched r D l b

theorem Presentation.realized (a : Presentation V t p q F E) :
    Realized (alphaActualSecondCenter V t) (fastIdeal V W) F p q ∧
    Realized (alphaActualSecondCenter V t) (slowIdeal V W) E p q := by
  have := a.left
  have := a.right
  have := BlowCenter.noetherian W
  exact ⟨ModifiedChart.restricted a.both.fast a.centre a.fast,ModifiedChart.restricted a.both.slow a.other a.slow⟩

end
end EPI.Incidence.Coble.ModifiedCentre
