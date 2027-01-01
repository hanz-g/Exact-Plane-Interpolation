import EPIPaperICommonApplicationCritical

/-! Only the two critical degrees at each multiplicity vector ever enter the remaining geometric tests. -/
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

theorem sorted_sequence {n : ℕ → TenOrders} {d : ℕ → ℕ}
    (p : ∀ t j, 0 < n t j)
    (a : Tendsto (fun t => radius (realOrders (n t))) atTop atTop)
    (b : Tendsto (fun t => unitOrder (realOrders (n t))) atTop (𝓝 equalUnit))
    (e : ∀ t, testDegree (n t) (d t)) :
    ∃ σ : ℕ → Equiv.Perm Ten,
      (∀ t, Critical (planeData (n t ∘ σ t) (d t)) (SmoothingWithArcs.size (n t))) ∧
      Along atTop (fun t => planeData (n t ∘ σ t) (d t))
        (fun t => SmoothingWithArcs.size (n t)) EPI.Tail.r (fun _ => 1) := by
  choose σ _ h using fun t => Slots.relabel (fun i => (n t i:ℤ))
  refine ⟨σ,fun t => permuted (p t) (e t) (h t),?_⟩
  have z : 0 < Real.sqrt 10 := by positivity
  have q (i : Ten) : Tendsto (fun t => (n t i:ℝ)/(radius (realOrders (n t))/Real.sqrt 10))
      atTop (𝓝 1) := by
    simpa only [equalUnit,unitOrder,realOrders,div_div_eq_mul_div,← div_mul_eq_mul_div,
      div_mul_cancel₀ _ z.ne'] using (tendsto_pi_nhds.mp b i).mul_const (Real.sqrt 10)
  exact along_critical n d σ (a.atTop_div_const z) q
    (fun t => test_near ⟨0,p _ 0⟩ (e t))


end
end EPI.Incidence.Coble.TwoWeights.Applications
