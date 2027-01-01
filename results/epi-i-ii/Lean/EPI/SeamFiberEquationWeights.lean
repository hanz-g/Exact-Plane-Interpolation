import EPI.SeamFiberEquationCentral

/-! Split off the indicated exceptional factors in the central total-transform formulas. -/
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
def remaining (e : FieldOfDefinition →+* K) :=
  ∏ j ∈ Finset.univ.erase (0 : Ten), ExceptionalWeight.point (specialList e) j

theorem slow_weights (e : FieldOfDefinition →+* K) :
    ExceptionalWeight.weight (specialList e) (ordersOf J) =
      ExceptionalWeight.weight (specialList e) (ordersOf Cusp.slow) *
        ExceptionalWeight.point (specialList e) 0 := by
  rw [slow_sum,ExceptionalWeight.sum,first_only]

theorem fast_weights (e : FieldOfDefinition →+* K) :
    ExceptionalWeight.weight (specialList e) lineOrders *
      ExceptionalWeight.weight (specialList e) (ordersOf J) ^ 11 =
      ExceptionalWeight.weight (specialList e) (ordersOf Cusp.fast) * remaining e := by
  rw [← ExceptionalWeight.scale,← ExceptionalWeight.sum,fast_sum,ExceptionalWeight.sum,old_only]
  rfl

theorem recombine {A : Type*} [CommMonoid A] {l j d r : A}
    (h : l * j ^ 11 = d * r) (L Q : A) :
    l * L * (j * Q) ^ 11 = d * (L * Q ^ 11 * r) := by
  rw [mul_pow]
  calc
    _ = (l * j ^ 11) * (L * Q ^ 11) := by ac_rfl
    _ = _ := by rw [h];ac_rfl

end
end EPI.Incidence.Coble.FiberEquation
