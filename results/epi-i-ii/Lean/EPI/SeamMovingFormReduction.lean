import EPI.SeamMovingFormMembers

/-! The entire special equations, including the line and the eleventh power with their scheme multiplicities. -/
namespace EPI.Incidence.Coble.MovingForm
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Hypersurface
open EPIOneMarkedRees EPI.PolynomialJet Image
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
theorem fast_residual_degree (V : Cover Y s) :
    (X 1 * V.equation ^ 11).IsHomogeneous 67 :=
  (isHomogeneous_X K 1).mul (V.sextic.degree.pow 11)

theorem fast_residual (V : Cover Y s) :
    MvPolynomial.map PowerSeries.constantCoeff (fastLift V) = X 1 * V.equation ^ 11 := by
  have c : residualRows (swift V .front) 0 = X 0 :=
    (V.more.main.2.1 0).trans V.center.line
  have l : affine (X 1 : H 3 K) = X 0 := by rw [affine,aeval_X];rfl
  rw [fastLift,form_map,CenterMeet.reduction,c,base_eq,PlaneOverlap.front,
    ← l,← map_pow,← map_mul,recover_form (fast_residual_degree V)]

theorem slow_residual (V : Cover Y s) :
    MvPolynomial.map PowerSeries.constantCoeff (slowLift V) = V.equation := by
  have c : residualRows (gentle V .front) 0 = 1 := V.more.mainSlow.leading
  have p : residualBase (gentle V .front) = residualBase (swift V .front) := by
    rw [residualBase,same_base];rfl
  rw [slowLift,form_map,CenterMeet.reduction,c,p,one_mul,pow_one,base_eq,PlaneOverlap.front,
    recover_form V.sextic.degree]

end
end EPI.Incidence.Coble.MovingForm
