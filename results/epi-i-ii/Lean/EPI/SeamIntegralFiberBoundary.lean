import EPI.SeamCrossingResult

/-! An exact degree prevents the hyperplane at infinity from contributing a component on either remaining chart. -/
namespace EPI.Incidence.Coble.IntegralFiber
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
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ}
theorem on_boundary [Infinite K] (l : f ≠ 0) (e : f.totalDegree = n)
    (i : Patch) (t : i ≠ .front) :
    ¬ X 0 ∣ PlaneOverlap.dehom K i (ValuedArc.form n f) := by
  subst n
  intro b
  have a : EPI.Leading.top f.totalDegree f ≠ 0 :=
    fun h => ((EPI.Leading.vanish (f:=f) le_rfl).mp h).elim l (lt_irrefl _)
  apply a
  let j : Fin 2 := if axis i = 1 then 0 else 1
  apply Saturation.detect (homogeneousComponent_isHomogeneous ..) j
  intro x r
  let w : Fin 2 → K := ![0,x j.rev]
  have d : eval w (PlaneOverlap.dehom K i (ValuedArc.form f.totalDegree f)) = 0 := by
    have q := map_dvd (eval w) b
    rw [eval_X,show w 0 = 0 from rfl,zero_dvd_iff] at q
    exact q
  have m : vector w i 0 = 0 := by cases i <;> first | contradiction | rfl
  have h : markCoordinate (vector w i 1,vector w i 2) = x := by
    funext k
    cases i
    · contradiction
    · change x 0 = 1 at r
      fin_cases k
      · exact r.symm
      rfl
    · change x 1 = 1 at r
      fin_cases k
      · rfl
      exact r.symm
  rw [CenterMeet.dehom_value,Crossing.infinite_value _ _ _ m,h] at d
  exact d

end
end EPI.Incidence.Coble.IntegralFiber
