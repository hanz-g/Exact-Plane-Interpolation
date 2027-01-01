import EPI.SeamStrictCurveChart

/-! The four relevant orders, retained after the scalar normalization of the slow curve. -/
namespace EPI.Incidence.Coble.StrictCurve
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
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.PlaneOverlap
open EPIOneMarkedRees EPI.PolynomialJet Image

variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
open EPI.Incidence.Coble.Cusp

theorem scale {p : K × K} {f : Bin K} {n : ℕ} (h : ExactOrder p f n)
    {c : K} (l : c ≠ 0) : ExactOrder p (c • f) n := by
  rw [MvPolynomial.smul_eq_C_mul]
  simpa only [zero_add] using (unit_order p ((isUnit_iff_ne_zero.mpr l).map MvPolynomial.C)).mul h

structure Orders (v : Ten → K × K) (F G : Bin K) : Prop where
  first_fast : ExactOrder (v 0) F 23
  first_slow : ExactOrder (v 0) G 1
  old_fast : ∀ r, ExactOrder (v (indexOf r)) F 21
  old_slow : ∀ r, ExactOrder (v (indexOf r)) G 2

theorem orders [CharZero K] [IsAlgClosed K] (H : LocalModel e v₀ q s P Y)
    {μ : Geometric K} (t : μ ≠ 0) : Orders v₀ q (μ • s) := by
  refine ⟨H.fast_actual.order 0,scale (H.slow_actual.order 0) t,fun r => ?_,fun r => ?_⟩
  · simpa [ordersOf,fast,systemClass,index_ne r] using H.fast_actual.order (indexOf r)
  simpa [ordersOf,slow,systemClass,index_ne r] using scale (H.slow_actual.order (indexOf r)) t

end
end EPI.Incidence.Coble.StrictCurve
