import EPIPaperICentreParameter
import EPIPaperICentrePair

/-! In a moving radial chart use the transition of the lifted base only modulo the parameter. The radius square is the pullback of the exceptional weight of the sextic. -/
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

open MvPolynomial
variable {i : Fin 2} {j : Ten} {B : Polys (PowerSeries K)}
variable {r : ℕ} {D : Expansion K 11} {w : Fin 2 → PowerSeries K}

theorem radial_sum (V : Cover T s)
    (a : Transition V.more.affineFast D (radial w i) (X 0 ^ 2) B (X 0 ^ r)) :
    principal (radial w i (PlaneOverlap.dehom _ .front (sexticLift V))) ⊔
      principal (stepOnPlane K) = principal (X 0 ^ 2 * D.base) ⊔ principal (stepOnPlane K) := by
  let g := PlaneBase.ofRing (radial w i)
  have h := congrArg (fun U => Scheme.IdealSheafData.comap U g) (plane_sum V .front)
  dsimp only [g,PlaneBase.ofRing] at h
  rw [comap_sup,comap_sup,Hypersurface.pull,Hypersurface.pull,Hypersurface.pull,swift,
    stepOnPlane,a.parameter,a.base,modulo] at h
  exact h

variable [CharZero K] [IsAlgClosed K]

theorem along_entry (V : Cover T s) (h : Over W PowerSeries.constantCoeff (specialList e) t)
    (d : Separated W) (L : ProjectiveMarks.Window W j)
    (a : Transition V.more.affineFast D (radial (W j) i) (X 0 ^ 2) B (X 0 ^ r)) :
    (alphaActualSecondCenter V t).comap (entry d L i) =
      (sheaf (ModifiedChart.baseCentre D)).comap (within L i) := by
  have z := parameter h _ _ (entry_family d L i)
  rw [← centre_sum,comap_sup,← z]
  apply on_open V h
  have g : (lifted V).comap (ProjectiveMarks.front (PowerSeries K)) =
      principal (PlaneOverlap.dehom _ .front (sexticLift V)) := lifted_patch V .front
  have b := weighted_equation d L i (ordersOf J) D.base
  rw [show ordersOf J j = 2 from rfl] at b
  rw [total,← comap_comp,entry_down,comap_comp,comap_comp,g,Hypersurface.pull,z,twice,← b,
    ← comap_sup,← comap_sup,radial_sum V a]

end
end EPI.Incidence.Coble.ModifiedCentre
