import EPIPaperICurveOrdinaryPoint
import EPIPaperISlowTatePair
import EPIPaperIMovingGeneric

/-! At the same smoothing as the slow system: a general point of the fast curve is ordinary for every prescribed finite list. In particular one may use the actual residual image. -/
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


variable {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}


open EPI.MovingZero MvPolynomial
variable [CharZero K]

theorem fast_ordinary (h : LocalModel e v f s P Z) (g : Bin (Geometric K)) (ng : res f g ≠ 0)
    (T : Finset (Geometric K)) {ι : Type*} [Fintype ι]
    (U : ι → Submodule (Geometric K) (Coord f)) [∀ i, FiniteDimensional (Geometric K) (U i)] :
    ∃ (Q : Fin 2 → Geometric K) (ρ : Coord f →ₐ[Geometric K] PowerSeries (Geometric K)),
      eval Q f = 0 ∧ eval Q g ≠ 0 ∧ Q ≠ P ∧ (∀ i, Q ≠ markCoordinate (v i)) ∧
      eval Q s ∉ T ∧ AtPoint ρ Q ∧ Function.Injective ρ ∧
      ρ (res f s) = PowerSeries.X + PowerSeries.C (eval Q s) ∧
      ∀ i n, finrank (Geometric K) ((U i).map (sectionJets ρ n)) =
        min (finrank (Geometric K) (U i)) n := by
  let := Deform.geometric_charZero K
  exact ordinary_point h.fast_prime h.single.cross g ng T U

end
end EPI.Incidence.Coble.SmoothingWithArcs
