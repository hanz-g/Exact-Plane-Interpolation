import EPI.SeamIntegralFiberGeneric

/-! The unmarked open in the integral plane curve contains the ordinary generic prime. -/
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
theorem integral_plane [Infinite K] (h : Prime f) (e : f.totalDegree = n) :
    IsIntegral (FiberEquation.member n f).subscheme := by
  have : IsDomain (CoordinateRing f) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime h.ne_zero).mpr h)
  rw [image_plane h.ne_zero e]
  exact Scheme.Hom.isIntegral_image _

theorem prime_mem (h : Prime f) (e : f.totalDegree = n) :
    ProjectiveMarks.front K (primePoint h) ∈ (FiberEquation.member n f).support := by
  have t : primePoint h ∈ (Hypersurface.principal f).support := by
    by_contra p
    change primePoint h ∈ (Hypersurface.principal f).support.compl at p
    rw [Saturation.open_spec] at p
    exact p (Ideal.subset_span (Set.mem_singleton f))
  rw [← FiberEquation.affine_member e.le,support_comap] at t
  exact t

theorem hits (d : Separated (coordsOf v)) (h : Prime f) (e : f.totalDegree = n) :
    Nonempty (pullback (outside (coordsOf v)).ι (FiberEquation.member n f).subschemeι).carrier := by
  obtain ⟨y,b⟩ : ProjectiveMarks.front K (primePoint h) ∈
      Set.range (FiberEquation.member n f).subschemeι := by
    rw [range_subschemeι]
    exact prime_mem h e
  have m : y ∈ Set.range (pullback.snd (outside (coordsOf v)).ι
      (FiberEquation.member n f).subschemeι) := by
    rw [Scheme.Pullback.range_snd,Set.mem_preimage,b]
    exact ⟨⟨_,outside_marks d h⟩,rfl⟩
  exact ⟨m.choose⟩

end
end EPI.Incidence.Coble.IntegralFiber
