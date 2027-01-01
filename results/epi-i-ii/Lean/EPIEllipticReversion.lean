import EPIEllipticRamifiedEmbedding

/-! Reversion removes the unit in a uniformizing parameter and preserves the residue of every series. -/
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

open PowerSeries

theorem revert_parameter {p : PowerSeries K}
    (a : PowerSeries.constantCoeff p = 0) (b : IsUnit (PowerSeries.coeff 1 p)) :
    ∃ ψ : PowerSeries K →ₐ[K] PowerSeries K, Function.Injective ψ ∧ ψ p = PowerSeries.X ∧
      ∀ x, PowerSeries.constantCoeff (ψ x) = PowerSeries.constantCoeff x := by
  let v := p.substInvOfIsUnit b
  have t : PowerSeries.HasSubst v := PowerSeries.HasSubst.substInvOfIsUnit p b
  have r : PowerSeries.HasSubst p := PowerSeries.HasSubst.of_constantCoeff_zero a
  let ψ : PowerSeries K →ₐ[K] PowerSeries K := PowerSeries.substAlgHom t
  have e (x : PowerSeries K) : ψ x = PowerSeries.subst v x :=
    congrFun (PowerSeries.coe_substAlgHom t) x
  have g (x : PowerSeries K) : PowerSeries.subst p (ψ x) = x := by
    rw [e,PowerSeries.subst_comp_subst_apply t r,
      PowerSeries.subst_substInvOfIsUnit_left p a b,PowerSeries.X_subst]
  refine ⟨ψ,Function.LeftInverse.injective (g:=PowerSeries.subst p) g,
    (e p).trans (PowerSeries.subst_substInvOfIsUnit_right p a b),fun x => ?_⟩
  rw [e]
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (PowerSeries.constantCoeff_substInvOfIsUnit p b) x

end
end EPI.Incidence.Coble.SmoothingWithArcs
