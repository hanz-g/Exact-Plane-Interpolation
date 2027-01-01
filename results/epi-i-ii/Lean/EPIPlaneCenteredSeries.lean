import EPIPlaneArbitraryBase

/-! Actual centered branch parametrizations over an arbitrary extension, with any prescribed nonzero crossing parameter. -/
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

def AtPoint (ρ : Coord s →ₐ[K] PowerSeries S) (u : Fin 2 → K) : Prop :=
  ∀ g : Bin K, PowerSeries.constantCoeff (ρ (res s g)) =
    algebraMap K S (MvPolynomial.eval u g)

theorem center_eval {w : Fin 2 → PowerSeries S}
    (r : PowerSeries.constantCoeff ∘ w = algebraMap K S ∘ u) (g : Bin K) :
    PowerSeries.constantCoeff (MvPolynomial.aeval w g) = algebraMap K S (MvPolynomial.eval u g) := by
  have e : PowerSeries.constantCoeff.comp (algebraMap K (PowerSeries S)) = algebraMap K S := by
    ext a
    change PowerSeries.constantCoeff (PowerSeries.C (algebraMap K S a)) = _
    rw [PowerSeries.constantCoeff_C]
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map,MarkedMeet.residue_eval,
    r,MvPolynomial.map_map,e,MvPolynomial.eval_map,← MvPolynomial.eval₂_comp]

theorem transverse_series (q : MarkedMeet.Crossing v f s u)
    {x : PowerSeries S} (a : PowerSeries.constantCoeff x = 0) :
    ∃ ρ : Coord s →ₐ[K] PowerSeries S, AtPoint ρ u ∧ ρ (res s f) = x := by
  obtain ⟨w,r,b,c⟩ := prescribe_over S q a (y:=0) (map_zero _)
  have e : ∀ g ∈ ideal s, MvPolynomial.aeval w g = 0 := by
    intro g h
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,c,zero_mul]
  exact ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval w) e,center_eval r,b⟩

theorem parameterized_branch [IsAlgClosed K] (ps : Prime s) (q : MarkedMeet.Crossing v f s u)
    {x : PowerSeries S} (a : PowerSeries.constantCoeff x = 0) (b : x ≠ 0) :
    ∃ ρ : Coord s →ₐ[K] PowerSeries S, AtPoint ρ u ∧ ρ (res s f) = x ∧
      Function.Injective (ρ.toLinearMap.liftBaseChange S) := by
  obtain ⟨ρ,c,d⟩ := transverse_series q a
  exact ⟨ρ,c,d,centered_branch ps ρ (x:=res s f)
    (by rw [d,PowerSeries.X_dvd_iff,a]) (by rwa [d])⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
