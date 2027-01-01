import EPIPaperICommonApplicationOnOneImage

/-! A uniform cone hypothesis pulls back along every sequence with the specified normalized limit. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}

theorem pull_cone {B : Div → ℝ → Prop} {q : ℕ → Div} {u : ℕ → ℝ}
    (c : ConeEventually B EPI.Tail.r (fun _ => 1))
    (g : Along atTop q u EPI.Tail.r (fun _ => 1)) :
    ∀ᶠ j in atTop, B (q j) (u j) := by
  obtain ⟨ε,h,M,_,e⟩ := c
  have a : ∀ᶠ j in atTop, ∀ t, |((q j).2 t:ℝ)/u j-1| < ε := by
    refine eventually_all.mpr fun t => ?_
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (g.mark t) ε h)
  filter_upwards [g.grows.eventually (eventually_ge_atTop M),
    Metric.tendsto_nhds.mp g.deg ε h,a] with j l r k
  exact e _ _ l ⟨by simpa only [Real.dist_eq] using r,k⟩

theorem cap_along {q : ℕ → Div} {u : ℕ → ℝ}
    (g : Along atTop q u EPI.Tail.r (fun _ => 1)) :
    ∀ᶠ j in atTop, ((EPI.Mixed.select (q j) (u j)).b:ℝ) ≤ 0.095*u j := by
  filter_upwards [g.limits.b.eventually_lt_const EPI.Elliptic.at_centre,
    g.grows.eventually_gt_atTop 0] with j l e
  exact ((div_lt_iff₀ e).mp l).le


end
end EPI.Incidence.Coble.TwoWeights.Applications
