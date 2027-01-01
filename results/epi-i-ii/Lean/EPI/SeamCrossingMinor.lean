import EPI.SeamCrossingDivided

/-! Cramer identities put a unit multiple of each translated variable in the intersection ideal. -/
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
def sumIdeal (f g : Bin K) : Ideal (Bin K) := Ideal.span {f} ⊔ Ideal.span {g}

theorem inverse_rows (h : Single v a b f g z) :
    ∃ u : Bin K, eval z u ≠ 0 ∧ ∀ i, u * ProjectiveMarks.delta z i ∈ sumIdeal f g := by
  obtain ⟨A,B,hf,hA,hB⟩ := divide h.cross.2.1
  obtain ⟨D,E,hg,hD,hE⟩ := divide h.cross.2.2.1
  refine ⟨A * E - B * D,?_,?_⟩
  · intro e
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at e
    apply h.cross.2.2.2
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,hA,hB,hD,hE]
    all_goals first | exact (mul_comm _ _).trans (e.trans (mul_comm _ _)) |
      exact (mul_comm _ _).trans (e.symm.trans (mul_comm _ _))
  have l : f ∈ sumIdeal f g := Ideal.mem_sup_left (Ideal.subset_span rfl)
  have r : g ∈ sumIdeal f g := Ideal.mem_sup_right (Ideal.subset_span rfl)
  intro i
  fin_cases i
  · convert sub_mem ((sumIdeal f g).mul_mem_left E l) ((sumIdeal f g).mul_mem_left B r) using 1
    rw [← hf,← hg]
    ring!
  · convert sub_mem ((sumIdeal f g).mul_mem_left A r) ((sumIdeal f g).mul_mem_left D l) using 1
    rw [← hf,← hg]
    ring!

end
end EPI.Incidence.Coble.Crossing
