import EPIEllipticUnitRoot
import EPIEllipticReversion

/-! Normalize a period of order d to the monomial of any positive degree divisible by d. No change to residue coefficients. -/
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

variable [Algebra K S]

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

theorem replace_parameter [CharZero K] [IsAlgClosed K] {d m : ℕ}
    (b : 0 < d) (p : 0 < m) (e : d ∣ m) {q : PowerSeries K}
    (f : ∃ V : PowerSeries K, IsUnit V ∧ q = PowerSeries.X^d * V) :
    ∃ ψ : PowerSeries K →ₐ[K] PowerSeries K, Function.Injective ψ ∧ ψ q = PowerSeries.X^m ∧
      ∀ x, PowerSeries.constantCoeff (ψ x) = PowerSeries.constantCoeff x := by
  obtain ⟨V,a,rfl⟩ := f
  obtain ⟨W,w,h⟩ := series_root b a
  have t : IsUnit (PowerSeries.coeff 1 (PowerSeries.X * W)) := by
    rw [PowerSeries.coeff_succ_X_mul 0,PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.isUnit_iff_constantCoeff.mp w
  obtain ⟨u,i,r,g⟩ := revert_parameter (by rw [map_mul,constantCoeff_X,zero_mul]) t
  obtain ⟨k,rfl⟩ := e
  have l : k ≠ 0 := by intro z; rw [z,mul_zero] at p; omega
  refine ⟨(PowerSeries.expand k l).comp u,(ramify_injective K l).comp i,?_,?_⟩
  · rw [AlgHom.comp_apply,← h,← mul_pow,map_pow,r,map_pow,PowerSeries.expand_X,
      ← pow_mul,mul_comm k]
  intro x
  rw [AlgHom.comp_apply,PowerSeries.constantCoeff_expand,g]

abbrev ClosureSeries (K : Type*) [Field K] := AlgebraicClosure (LaurentSeries K)

structure BaseParameter (K : Type*) [Field K] (q : PowerSeries K) (m : ℕ) where
  change : PowerSeries K →ₐ[K] PowerSeries K
  start : ∀ t, PowerSeries.constantCoeff (change t) = PowerSeries.constantCoeff t
  period : change q = PowerSeries.X^m
  φ : Geometric K →+* ClosureSeries K
  commutes : ∀ t, φ (genericMap K t) =
    algebraMap (LaurentSeries K) (ClosureSeries K) (includePS K (change t))

theorem monomial_period [CharZero K] [IsAlgClosed K] {d m : ℕ}
    (b : 0 < d) (p : 0 < m) (e : d ∣ m) {q : PowerSeries K}
    (f : ∃ V : PowerSeries K, IsUnit V ∧ q = PowerSeries.X^d * V) :
    Nonempty (BaseParameter K q m) := by
  obtain ⟨u,i,r,z⟩ := replace_parameter b p e f
  let g := (algebraMap (LaurentSeries K) (ClosureSeries K)).comp ((includePS K).comp u.toRingHom)
  have j : Function.Injective g := (algebraMap (LaurentSeries K) (ClosureSeries K)).injective.comp
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp i)
  obtain ⟨φ,w⟩ := extend_coefficient g j
  exact ⟨⟨u,z,r,φ,w⟩⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
