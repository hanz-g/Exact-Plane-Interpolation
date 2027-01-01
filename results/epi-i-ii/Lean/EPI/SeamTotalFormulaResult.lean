import EPI.SeamTotalFormulaArc

/-! The two total-transform identities on the formal family with the exponents of Proposition 2.1. -/
namespace EPI.Incidence.Coble.TotalFormula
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
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
open EPI.Incidence.Coble.RelativeCurve
variable [CharZero K]

theorem fast_total (a : StrictCurve.Global V W) :
    (MovingForm.fast V).comap (down W) =
      ExceptionalWeight.weight W (ordersOf Cusp.fast) * fastIdeal V W :=
  total_factor (ProjectiveMarks.lifted a.changes) (a.equations.fast_local .front) (fast_exact a)

theorem slow_total (a : StrictCurve.Global V W) :
    (MovingForm.slow V).comap (down W) =
      ExceptionalWeight.weight W (ordersOf Cusp.slow) * slowIdeal V W :=
  total_factor (ProjectiveMarks.lifted a.changes) (a.equations.slow_local .front) (slow_exact a)

end
end EPI.Incidence.Coble.TotalFormula
