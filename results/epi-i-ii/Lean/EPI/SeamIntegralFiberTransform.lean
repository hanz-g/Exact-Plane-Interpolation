import EPI.SeamIntegralFiberPlane

/-! The strict transform of an integral plane curve is integral, by taking the image of its nonempty unmarked open. -/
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
variable {W : Ten → Fin 2 → K} {I : (ProjectiveMarks.Plane K).IdealSheafData}

theorem from_unmarked (W : Ten → Fin 2 → K) (I : (ProjectiveMarks.Plane K).IdealSheafData) :
    StrictCurve.transform W I = (pullback.fst (outside W).ι I.subschemeι ≫ plain W).ker := by
  rw [StrictCurve.closure,BlowCenter.exceptional,compl_support_comap]
  change close _ (down W ⁻¹ᵁ outside W) = _
  rw [← plain_range,Saturation.along,← comap_comp,plain_down,Scheme.Hom.ker_comp,
    ker_fst_of_isClosedImmersion,ker_subschemeι]

theorem integral_transform (h : IsIntegral I.subscheme)
    (l : Nonempty (pullback (outside W).ι I.subschemeι).carrier) :
    IsIntegral (StrictCurve.transform W I).subscheme := by
  have := isIntegral_of_isOpenImmersion (pullback.snd (outside W).ι I.subschemeι)
  rw [from_unmarked]
  exact Scheme.Hom.isIntegral_image _

theorem integral [Infinite K] (d : Separated (coordsOf v)) (h : Prime f) (e : f.totalDegree = n) :
    IsIntegral (FiberEquation.curve v n f).subscheme :=
  integral_transform (integral_plane h e) (hits d h e)

theorem actual [Infinite K] (d : Separated (coordsOf v)) (p : Actual v a f) (h : Prime f) :
    IsIntegral (FiberEquation.curve v a.1.toNat f).subscheme :=
  integral d h (by rw [← p.degree];simp)

end
end EPI.Incidence.Coble.IntegralFiber
