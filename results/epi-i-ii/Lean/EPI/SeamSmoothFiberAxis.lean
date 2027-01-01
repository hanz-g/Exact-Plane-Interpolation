import EPI.SeamSmoothFiberOrdinary

/-! On a radial open the inverse image of the exceptional divisor is the actual axis. The strict equation is the tangent-cone chart equation. -/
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
variable {j : Ten} {k : Fin 2}
variable (d : Separated (coordsOf v)) (L : ProjectiveMarks.Window (coordsOf v) j)

theorem axis_test (x : SpecOf (RingOf L k))
    (t : entry d L k x ∉ Set.range (plain (coordsOf v))) :
    X 0 ∈ (within L k x).asIdeal := by
  have p : (plain (coordsOf v)).opensRange = (BlowCenter.exceptional (coordsOf v)).support.compl := by
    rw [plain_range,BlowCenter.exceptional,compl_support_comap]
  change x ∉ (entry d L k ⁻¹ᵁ (plain (coordsOf v)).opensRange) at t
  rw [p,← compl_support_comap,StrictCurve.radius_pull,compl_support_comap,
    Saturation.open_spec] at t
  exact of_not_not t

theorem entry_ideal [Infinite K] (p : Actual v a F) (k : Fin 2) :
    (FiberEquation.curve v a.1.toNat F).comap (entry d L k) =
      (Hypersurface.principal (strict (v j) k (ordersOf a j) F)).comap (within L k) := by
  have l : F.totalDegree ≤ a.1.toNat := by rw [← p.degree];omega
  exact StrictCurve.on_entry d L k (FiberEquation.affine_member l)
    ((TotalFormula.radial_field _ _ _).trans (strict_factor k (p.order j).1))
    (prime_cancel prime_X (primitive (p.order j) k))

end
end EPI.Incidence.Coble.SmoothFiber
