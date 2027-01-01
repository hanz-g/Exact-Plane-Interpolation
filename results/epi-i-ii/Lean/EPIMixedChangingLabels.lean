import EPIMixedRankConclusion

/-! Critical degrees remain in the limiting direction after arbitrary changing permutations. -/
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


def size (n : TenOrders) := radius (realOrders n) / Real.sqrt 10

theorem along_critical (n : ℕ → TenOrders) (d : ℕ → ℕ) (σ : ℕ → Equiv.Perm Ten)
    (g : Tendsto (fun t => size (n t)) atTop atTop)
    (u : ∀ i, Tendsto (fun t => (n t i : ℝ)/size (n t)) atTop (𝓝 1))
    (e : ∀ t, |(d t:ℝ) - radius (realOrders (n t))| < 2) :
    Along atTop (fun t => planeData (n t ∘ σ t) (d t)) (fun t => size (n t))
      EPI.Tail.r (fun _ => 1) := by
  refine ⟨g,?_,?_⟩
  · simp only [planeData,Int.cast_natCast]
    apply scale_shift (b:=fun t => radius (realOrders (n t))) (fun t => (e t).le)
      (tendsto_inv_atTop_zero.comp g)
    apply tendsto_const_nhds.congr'
    filter_upwards [g.eventually (eventually_gt_atTop 0)] with t v
    change Real.sqrt 10 = radius (realOrders (n t)) / size (n t)
    rw [eq_div_iff v.ne',size,mul_div_cancel₀ _ (by positivity)]
  · intro j
    simp only [planeData,Function.comp_apply,Int.cast_natCast]
    refine tendsto_def.mpr (fun A hA => ?_)
    have h : ∀ᶠ t in atTop, ∀ i, (n t i:ℝ)/size (n t) ∈ A :=
      eventually_all.mpr fun i => (u i).eventually hA
    exact h.mono (fun t k => k (σ t j))

end
end EPI.Incidence.Coble.SmoothingWithArcs
