import EPI.SeamFiberEquationCompareMember

/-! Both geometric generic fibre ideals are the strict transforms of the specified plane curves. -/
namespace EPI.Incidence.Coble.FiberEquation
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
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.TotalFormula
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
-- Keep the plane and the surface over the algebraic closure on the same ring instance.
attribute [local instance 2100] Field.toCommRing
variable [CharZero K]
variable {t : Surface (coordsOf v₀) ⟶ Surface W}

theorem generic_fast (h : Over W (genericMap K) (coordsOf v₀) t)
    (b : StrictCurve.Global V W) (l : q.totalDegree ≤ 67) :
    (fastIdeal V W).comap t = curve v₀ 67 q :=
  geometric_member h (fast_total b) (MovingForm.generic_fast_ideal V) l (fast_index b.orders)

theorem generic_slow (h : Over W (genericMap K) (coordsOf v₀) t)
    (b : StrictCurve.Global V W) (l : s.totalDegree ≤ 6) :
    (slowIdeal V W).comap t = curve v₀ 6 s :=
  geometric_member h (slow_total b) (MovingForm.generic_slow_ideal V) l (slow_index b.orders)

end
end EPI.Incidence.Coble.FiberEquation
