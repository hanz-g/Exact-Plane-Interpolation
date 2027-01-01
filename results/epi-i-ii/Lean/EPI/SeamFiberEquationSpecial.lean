import EPI.SeamFiberEquationWeights

/-! The special fibre ideals of the two strict transforms on the marked surface, with all exceptional components and multiplicities. -/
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
variable [CharZero K] [IsAlgClosed K] {t : central e ⟶ Surface W}

theorem special_slow (h : Over W PowerSeries.constantCoeff (specialList e) t)
    (b : StrictCurve.Global V W) :
    (slowIdeal V W).comap t = center V * ExceptionalWeight.point (specialList e) 0 := by
  refine residual h (slow_total b) ?_
  rw [MovingForm.special_slow]
  change (sextic V).comap _ = _
  rw [center_factor V h.apart,slow_weights, mul_assoc,mul_comm _ (center V)]

theorem special_fast (h : Over W PowerSeries.constantCoeff (specialList e) t)
    (b : StrictCurve.Global V W) :
    (fastIdeal V W).comap t = oldLine e * center V ^ 11 * remaining e := by
  refine residual h (fast_total b) ?_
  rw [special_product,comap_mul,comap_pow,line_factor h.apart,center_factor V h.apart]
  exact recombine (fast_weights e) _ _

end
end EPI.Incidence.Coble.FiberEquation
