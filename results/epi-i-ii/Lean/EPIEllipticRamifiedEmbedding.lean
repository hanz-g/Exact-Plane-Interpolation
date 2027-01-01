import EPIPlaneCenteredSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-! The coefficient embedding sends the original base parameter to any positive integral power in the Laurent field. -/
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

theorem ramify_injective (K : Type*) [Field K] (a : n ≠ 0) :
    Function.Injective (PowerSeries.expand n a (R:=K)) := by
  intro x y e
  apply PowerSeries.ext
  intro j
  have t := congrArg (PowerSeries.coeff (n*j)) e
  rwa [PowerSeries.coeff_expand_mul,PowerSeries.coeff_expand_mul] at t

theorem extend_coefficient {L : Type*} [Field L] [IsAlgClosed L]
    (g : PowerSeries K →+* L) (i : Function.Injective g) :
    ∃ φ : Geometric K →+* L, ∀ x, φ (genericMap K x) = g x := by
  let f : Laurent K →+* L := IsFractionRing.lift i
  let := f.toAlgebra
  let φ : Geometric K →ₐ[Laurent K] L := IsAlgClosed.lift
  refine ⟨φ.toRingHom,fun x => ?_⟩
  change φ (algebraMap (Laurent K) (Geometric K) (algebraMap (PowerSeries K) _ x)) = g x
  rw [φ.commutes]
  exact IsFractionRing.lift_algebraMap (K:=Laurent K) i x

theorem ramified_embedding {L : Type*} [Field L] [IsAlgClosed L] [Algebra (LaurentSeries K) L]
    (a : n ≠ 0) :
    ∃ φ : Geometric K →+* L, ∀ x, φ (genericMap K x) =
      algebraMap (LaurentSeries K) L (includePS K (PowerSeries.expand n a x)) := by
  let g := (algebraMap (LaurentSeries K) L).comp
    ((includePS K).comp (PowerSeries.expand n a).toRingHom)
  exact extend_coefficient g ((algebraMap (LaurentSeries K) L).injective.comp
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp (ramify_injective K a)))

end
end EPI.Incidence.Coble.SmoothingWithArcs
