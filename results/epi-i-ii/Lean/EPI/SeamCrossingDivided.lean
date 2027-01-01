import EPI.SeamSmoothFiberResult

/-! Coefficients of an equation in the translated coordinates recover both partials at the point. -/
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
theorem pair (z : Fin 2 → K) :
    generators z = Ideal.span {delta z 0, delta z 1} := by
  rw [generators]
  congr 1
  ext x
  simp [Fin.exists_fin_two,eq_comm]

theorem divide (hf : eval z f = 0) :
    ∃ A B : Bin K, A * delta z 0 + B * delta z 1 = f ∧
      eval z (pderiv 0 f) = eval z A ∧ eval z (pderiv 1 f) = eval z B := by
  have m : f ∈ generators z := by
    rw [← generators_eq]
    exact RingHom.mem_ker.mpr hf
  rw [pair,Ideal.mem_span_pair] at m
  obtain ⟨A,B,rfl⟩ := m
  refine ⟨A,B,rfl,?_⟩
  simp [ProjectiveMarks.delta,pderiv_X]

end
end EPI.Incidence.Coble.Crossing
