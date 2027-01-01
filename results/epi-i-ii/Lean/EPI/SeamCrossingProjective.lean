import EPI.SeamCrossingInfinity

/-! Every unmarked projective common zero is proportional to the ordinary transverse crossing. -/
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
variable {P : Fin 3 → K}

theorem to_front (p : Actual v a f) (r : P 0 ≠ 0) {w : K × K}
    (t : P = P 0 • planePoint w) (h : eval P (ValuedArc.form a.1.toNat f) = 0) :
    eval (markCoordinate w) f = 0 := by
  have l : f.totalDegree ≤ a.1.toNat := by rw [← p.degree];omega
  rw [t,(ValuedArc.form_degree a.1.toNat f).eval_smul,← Coble.affine_value,ValuedArc.affine_form l] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ r)

theorem projective (p : Actual v a f) (q : Actual v b g) (h : Single v a b f g z)
    (nz : P ≠ 0) (o : ¬ MarkedPoint v P)
    (l : eval P (ValuedArc.form a.1.toNat f) = 0)
    (r : eval P (ValuedArc.form b.1.toNat g) = 0) :
    P 0 ≠ 0 ∧ P = P 0 • planePoint (z 0,z 1) := by
  have n : P 0 ≠ 0 := by
    intro e
    have nn : ∃ i, markCoordinate (P 1,P 2) i ≠ 0 := by
      by_contra! t
      apply nz
      funext k
      fin_cases k
      · exact e
      · exact t 0
      exact t 1
    rw [infinite_value _ _ _ e] at l r
    have s := h.only (.infinity _ nn) l r
    contradiction
  let w := (P 1 / P 0,P 2 / P 0)
  have t : P = P 0 • planePoint w := by
    funext i
    fin_cases i <;> simp [planePoint,w,mul_div_cancel₀ _ n]
  have d : ∀ i, markCoordinate w ≠ markCoordinate (v i) := by
    intro i e
    have c : w = v i := Prod.ext (congrFun e 0) (congrFun e 1)
    exact o ⟨i,n,c ▸ t⟩
  have s := h.only (.ordinary _ d) (to_front p n t l) (to_front q n t r)
  have e : markCoordinate w = z := by cases s;rfl
  rw [← e]
  exact ⟨n,t⟩

end
end EPI.Incidence.Coble.Crossing
