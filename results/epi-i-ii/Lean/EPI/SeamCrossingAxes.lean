import EPI.SeamCrossingSection

/-! A common prime on an exceptional axis would give a common direction in the two initial forms. -/
namespace EPI.Incidence.Coble.Crossing
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
open EPI.Incidence.Coble.MarkedMeet
variable {K : Type u} [Field K] {v : Ten → K × K} {a b : Div}
variable {f g : Bin K} {z : Fin 2 → K}
def intersection (v : Ten → K × K) (a b : Div) (f g : Bin K) : (general v).IdealSheafData :=
  FiberEquation.curve v a.1.toNat f ⊔ FiberEquation.curve v b.1.toNat g

variable [IsAlgClosed K]
variable (d : Separated (coordsOf v)) (p : Actual v a f) (q : Actual v b g)
variable (h : Single v a b f g z)
include d p q h

theorem no_axis {j : Ten} (L : ProjectiveMarks.Window (coordsOf v) j)
    (k : Fin 2) (x : SpecOf (RingOf L k))
    (o : entry d L k x ∉ Set.range (plain (coordsOf v))) :
    entry d L k x ∉ (intersection v a b f g).support := by
  intro t
  have s := pull_support _ _ t
  rw [intersection,comap_sup,SmoothFiber.entry_ideal d L p,SmoothFiber.entry_ideal d L q,
    support_sup,support_comap,support_comap] at s
  obtain ⟨w,l,_⟩ := in_open ⊤ (x:=within L k x) (by trivial)
  have e := (atCoord_mem w (X 0)).mp (l (SmoothFiber.axis_test d L x o))
  rw [eval_X] at e
  have m := (atCoord_mem w _).mp (l (vanishes s.1))
  have n := (atCoord_mem w _).mp (l (vanishes s.2))
  rw [exceptional_value _ (p.order j).1 e] at m
  rw [exceptional_value _ (q.order j).1 e] at n
  have y := h.only (.above j (ray k (w 1)) ⟨k,by simp [PlaneBlowup.ray]⟩) m n
  contradiction

end
end EPI.Incidence.Coble.Crossing
