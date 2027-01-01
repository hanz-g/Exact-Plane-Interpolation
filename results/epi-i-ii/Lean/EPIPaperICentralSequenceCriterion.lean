import EPIPaperICentralComparison

/-! Sufficiency of critical central tests. Choices of the ordering,
weights, powers and both cokernel classes may depend on the test.
The underlying pair of curves stays fixed. -/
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


open CentralJets EPI.Directional Filter Topology
variable {v : Ten → K × K} {f s : Bin K} {X : Actual v fast f} {Y : Actual v slow s}

def attains (X : Actual v fast f) (Y : Actual v slow s)
    (m : TenOrders) (d : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm Ten) (z : TestRow fast → K) (w : TestRow slow → K)
    (q p a c : ℕ), 0 < q ∧ 0 < p ∧ 0 < a ∧ 0 < c ∧
    centralCount X Y m d σ z w q p a c ≤ tri (d+1) - jetLength m

theorem central_sharp (h : CentralComparison X Y)
    {m : TenOrders} {d : ℕ} (u : attains X Y m d) :
    upperAt m d ∧ PrimeTest m (d+1) := by
  obtain ⟨σ,z,w,q,p,a,c,b,g,l,r,t⟩ := u
  have j := (h m d σ z w q p a c b g l r).trans t
  exact ⟨j,(genericDim_eq_iff _ _).mp (le_antisymm j (expected_le _ _))⟩

def centralTail (X : Actual v fast f) (Y : Actual v slow s) : Prop :=
  ∀ (n : ℕ → TenOrders) (d : ℕ → ℕ), (∀ t i, 0 < n t i) →
    Tendsto (fun t => radius (realOrders (n t)) / Real.sqrt 10) atTop atTop →
    (∀ i, Tendsto (fun t => (n t i : ℝ)/(radius (realOrders (n t))/Real.sqrt 10))
      atTop (𝓝 1)) →
    (∀ t, |(d t:ℝ) - radius (realOrders (n t))| < 2) →
    (∀ t, testDegree (n t) (d t)) → ∃ t, attains X Y (n t) (d t)

/-- One success on each sequence suffices, by taking a subsequence
of failures. The selected ordering is allowed to change at every index. -/
theorem central_eventual (g : centralTail X Y)
    (n : ℕ → TenOrders) (d : ℕ → ℕ) (j : ∀ t i, 0 < n t i)
    (a : Tendsto (fun t => radius (realOrders (n t))) atTop atTop)
    (b : Tendsto (fun t => unitOrder (realOrders (n t))) atTop (𝓝 equalUnit))
    (e : ∀ t, testDegree (n t) (d t)) :
    ∀ᶠ t in atTop, attains X Y (n t) (d t) := by
  have z : 0 < Real.sqrt 10 := by positivity
  have q (i : Ten) : Tendsto (fun t => (n t i:ℝ)/(radius (realOrders (n t))/Real.sqrt 10))
      atTop (𝓝 1) := by
    simpa only [equalUnit,unitOrder,realOrders,div_div_eq_mul_div,← div_mul_eq_mul_div,
      div_mul_cancel₀ _ z.ne'] using (tendsto_pi_nhds.mp b i).mul_const (Real.sqrt 10)
  by_contra bad
  obtain ⟨σ,s,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  obtain ⟨t,k⟩ := g (n ∘ σ) (d ∘ σ) (fun t => j (σ t)) ((a.atTop_div_const z).comp s)
    (fun i => (q i).comp s) (fun t => test_near ⟨0,j _ 0⟩ (e (σ t))) (fun t => e (σ t))
  exact h t k

theorem central_sequence (h : CentralComparison X Y) (g : centralTail X Y) :
    sequenceRank equalUnit := fun n d j a b e =>
  (central_eventual g n d j a b e).mono (fun _ l => (central_sharp h l).1)

theorem central_threshold (h : CentralComparison X Y) (g : centralTail X Y) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ n : TenOrders, (∀ i, 0 < n i) →
      M ≤ radius (realOrders n) → radius (equalUnit - unitOrder (realOrders n)) < r →
      ∀ d, testDegree n d → upperAt n d :=
  uniform_pair (central_sequence h g)

end
end EPI.Incidence.Coble.SmoothingWithArcs
