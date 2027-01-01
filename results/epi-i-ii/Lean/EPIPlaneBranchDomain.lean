import EPIPaperIFromGerms
import Mathlib.RingTheory.KrullDimension.Polynomial
import BiranIINativeAffineRationalTensorDomain

/-! The affine plane curve stays integral after a field extension. A nonconstant branch is faithful. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

open BiranII.NativeAffineRationalTensorDomain
variable [Algebra K S]

theorem plane_domain [IsAlgClosed K] (S : Type u) [Field S] [Algebra K S] (ps : Prime s) :
    IsDomain (S ⊗[K] Coord s) := by
  have : IsDomain (Coord s) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime ps.ne_zero).mpr ps)
  have : IsDomain (Coord s ⊗[K] S) :=
    actual_affine_tensor_domain_of_rational_separation K (Coord s) S
      (actual_affine_rational_point_detects_nonzero K (Coord s))
  exact (Algebra.TensorProduct.comm K S (Coord s)).toMulEquiv.isDomain

theorem faithful_of_centered {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (π : R →+* PowerSeries S) {x : R} (a : PowerSeries.X ∣ π x) (b : π x ≠ 0) :
    Function.Injective π := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra q
  have h := (RingHom.ker_isPrime π).isMaximal_of_ne_bot q
  let e := PowerSeries.constantCoeff.comp π
  have le : RingHom.ker π ≤ RingHom.ker e := by
    intro r z
    rw [RingHom.mem_ker] at z ⊢
    unfold e
    rw [RingHom.comp_apply,z,map_zero]
  have eq := h.eq_of_le (RingHom.ker_isPrime e).ne_top le
  apply b
  rw [← RingHom.mem_ker,eq,RingHom.mem_ker]
  change PowerSeries.constantCoeff (π x) = 0
  obtain ⟨t,w⟩ := a
  rw [w,map_mul,constantCoeff_X,zero_mul]

end
end EPI.Incidence.Coble.SmoothingWithArcs
