import EPI.SeamFiberEquationProduct
import EPI.SeamFiberEquationOrders

/-! Separate total-transform formulas for the sample sextic and the old line. -/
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
def oldLine (e : FieldOfDefinition →+* K) : (central e).IdealSheafData :=
  StrictCurve.transform (specialList e) (line K)

def center (V : Cover Y s) : (central e).IdealSheafData :=
  StrictCurve.transform (specialList e) (sextic V)

variable [CharZero K]

theorem line_factor (d : Separated (specialList e)) :
    (line K).comap (down (specialList e)) =
      ExceptionalWeight.weight (specialList e) lineOrders * oldLine e := by
  have q : (line K).comap (ProjectiveMarks.front K) = Hypersurface.principal (X 0 : Bin K) := by
    rw [line,read,affine,aeval_X]
    rfl
  exact over_field (v:=site (point e)) d q (coordinate_actual e).order

theorem center_factor [IsAlgClosed K] (V : Cover Y s) (d : Separated (specialList e)) :
    (sextic V).comap (down (specialList e)) =
      ExceptionalWeight.weight (specialList e) (ordersOf J) * center V :=
  over_field (v:=site (point e)) d (read V.sextic.degree) (affine_sextic e V.sextic).1.order

end
end EPI.Incidence.Coble.FiberEquation
