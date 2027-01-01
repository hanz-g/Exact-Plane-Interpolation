import EPI.SeamSmoothFiberDerivative

/-! Euler's identity supplies the missing partial in every characteristic. All possible plane singularities are marked. -/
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
theorem pivot (z : Fin 2 → K) (i : Patch) : vector z i (axis i) = 1 := by
  cases i <;> rfl

theorem homogeneous_singular (d : P.IsHomogeneous n)
    (h : Singular z (PlaneOverlap.dehom K i P)) : Singular (vector z i) P := by
  have w : eval (vector z i) P = 0 := (CenterMeet.dehom_value i P z).symm.trans h.1
  have a (k : Fin 3) (q : k ≠ axis i) : eval (vector z i) (pderiv k P) = 0 := by
    obtain ⟨j,rfl⟩ := (PlaneOverlap.exhaustive i k).resolve_left q
    rw [← partial_value]
    exact h.2 j
  refine ⟨w,fun k => ?_⟩
  by_cases q : k = axis i
  · subst k
    have e := diff_euler d (vector z i)
    change (∑ k : Fin 3, vector z i k * eval (vector z i) (pderiv k P)) = _ at e
    rw [Finset.sum_eq_single_of_mem (axis i) (Finset.mem_univ _),pivot,one_mul,w,mul_zero] at e
    · exact e
    intro k _ q
    rw [a k q,mul_zero]
  exact a k q

theorem singular_marked (p : SmoothMarked v a F)
    (t : Singular z (PlaneOverlap.dehom K i (ValuedArc.form a.1.toNat F))) :
    MarkedPoint v (vector z i) :=
  p.plane _ (CenterMeet.chart_not_zero i z)
    (homogeneous_singular (ValuedArc.form_degree ..) t)

end
end EPI.Incidence.Coble.SmoothFiber
