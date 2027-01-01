import EPI.SeamSmoothFiberAxis

/-! All scheme points, on and off the exceptional divisors, are smooth of relative dimension one. -/
namespace EPI.Incidence.Coble.SmoothFiber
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
variable {K : Type u} [Field K] {P : H 3 K} {n : ℕ}
variable {v : Ten → K × K} {F : Bin K} {a : Div}
variable {i : Patch} {z : Fin 2 → K}
variable [IsAlgClosed K]
variable (d : Separated (coordsOf v)) (p : SmoothMarked v a F)
include d p

theorem exceptional_chart {j : Ten} (L : ProjectiveMarks.Window (coordsOf v) j)
    (k : Fin 2) (x : SpecOf (RingOf L k))
    (h : entry d L k x ∉ Set.range (plain (coordsOf v))) :
    JacobianOpen.At (FiberEquation.curve v a.1.toNat F) (family (coordsOf v))
      (entry d L k x) := by
  rw [JacobianOpen.restrict,entry_ideal d L p.actual,entry_family,← JacobianOpen.restrict]
  exact JacobianOpen.on_axis (axis_test d L x h) (p.exceptional j k)

theorem at_point (x : general v) :
    JacobianOpen.At (FiberEquation.curve v a.1.toNat F) (family (coordsOf v)) x := by
  by_cases t : x ∈ Set.range (plain (coordsOf v))
  · obtain ⟨y,rfl⟩ := t
    exact plain_chart d p y
  obtain ⟨j,k,y,rfl⟩ := (covering d (chooseAll d) x).resolve_left t
  exact exceptional_chart d p _ _ y t

theorem smooth :
    SmoothOfRelativeDimension 1
      ((FiberEquation.curve v a.1.toNat F).subschemeι ≫ family (coordsOf v)) :=
  JacobianOpen.global (at_point d p)

end
end EPI.Incidence.Coble.SmoothFiber
