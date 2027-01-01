import EPI.SeamIntegralFiberClosure
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-! The generic prime of an irreducible affine equation avoids all marked sections, including for a line. -/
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
theorem no_point (w : Fin 2 → K) (h : Prime f)
    (a : f ∣ ProjectiveMarks.delta w 0) (b : f ∣ ProjectiveMarks.delta w 1) : False := by
  let z : Fin 2 → K := ![w 0,w 1+1]
  have n : ProjectiveMarks.delta w 0 ≠ 0 := by
    intro e
    have c := congrArg (eval (fun i => w i + 1)) e
    rw [ProjectiveMarks.evaluate,map_zero] at c
    simp at c
  have m : Prime (ProjectiveMarks.delta w 0) := by
    apply Cusp.degree_one_prime _ n
    · intro t
      apply (t.map (eval w)).ne_zero
      rw [ProjectiveMarks.evaluate,sub_self]
    exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have u := map_dvd (eval z) ((h.irreducible.dvd_symm m.irreducible a).trans b)
  rw [ProjectiveMarks.evaluate,ProjectiveMarks.evaluate,show z 0 = w 0 from rfl,
    show z 1 = w 1 + 1 from rfl,sub_self,zero_dvd_iff] at u
  simp at u

def primePoint (h : Prime f) : SpecOf (Bin K) :=
  (⟨Ideal.span {f},(Ideal.span_singleton_prime h.ne_zero).mpr h⟩ : PrimeSpectrum (Bin K))

theorem outside_marks (d : Separated (coordsOf v)) (h : Prime f) :
    ProjectiveMarks.front K (primePoint h) ∈ outside (coordsOf v) := by
  change _ ∉ ((centre (coordsOf v)).support : Set (ProjectiveMarks.Plane K))
  rw [ProjectiveMarks.support d,Set.mem_iUnion]
  rintro ⟨j,x,t⟩
  have r : atMark (coordsOf v j) x = primePoint h := (ProjectiveMarks.front K).isOpenEmbedding.injective t
  have m : ∀ i, f ∣ ProjectiveMarks.delta (coordsOf v j) i := by
    intro i
    apply Ideal.mem_span_singleton.mp
    change _ ∈ (primePoint h).asIdeal
    rw [← r]
    change eval (coordsOf v j) _ ∈ x.asIdeal
    rw [ProjectiveMarks.evaluate,sub_self]
    exact x.asIdeal.zero_mem
  exact no_point _ h (m 0) (m 1)

end
end EPI.Incidence.Coble.IntegralFiber
