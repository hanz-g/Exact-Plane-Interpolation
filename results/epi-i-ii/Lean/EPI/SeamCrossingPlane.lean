import EPI.SeamCrossingLocal

/-! On the ambient projective plane the two ordinary equations cut out a reduced point locally. -/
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
abbrev Together (a b : Div) (f g : Bin K) :=
  FiberEquation.member a.1.toNat f ⊔ FiberEquation.member b.1.toNat g

theorem at_plane (p : Actual v a f) (q : Actual v b g) (h : Single v a b f g z)
    (y : SpecOf K) :
    EqualNear (Together a b f g) (markedPoint z).ker (markedPoint z y) := by
  have l : f.totalDegree ≤ a.1.toNat := by rw [← p.degree];omega
  have r : g.totalDegree ≤ b.1.toNat := by rw [← q.degree];omega
  have : IsClosedImmersion (atMark z ≫ ProjectiveMarks.front K) := closed_point z
  change EqualNear _ (atMark z ≫ ProjectiveMarks.front K).ker
    (ProjectiveMarks.front K (atMark z y))
  rw [Crossing.restrict,Together,comap_sup,FiberEquation.affine_member l,
    FiberEquation.affine_member r,pull_kernel,point_formula,Hypersurface.principal,
    Hypersurface.principal,← sheaf_sup]
  obtain ⟨u,hu,e⟩ := away h
  let j := Spec.map (CommRingCat.ofHom (algebraMap (Bin K) (Localization.Away u)))
  have : IsOpenImmersion j := by unfold j;infer_instance
  refine ⟨_,j,this,?_,?_⟩
  · change atMark z y ∈ j.opensRange
    rw [show j.opensRange = PrimeSpectrum.basicOpen u from
      Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (Bin K)) u]
    intro t
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (show eval z u ∈ y.asIdeal from t)
      (isUnit_iff_ne_zero.mpr hu))
  unfold j
  rw [pull_spec,pull_spec,← e]
  rfl

end
end EPI.Incidence.Coble.Crossing
