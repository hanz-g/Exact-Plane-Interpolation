import EPIPaperICommonAuxiliaryCapExactness

/-! I, B. The existing proof estimates give two more radii with exactly the hypotheses of B. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open EPI.Ten.Nagata EPI.TenSmall EPI.Sextic
open EPI.Directional EPI.Incidence.Marked
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! I, B. The same hypotheses as theoremB093 also give the two numerical estimates already available in the existing proof. -/
open BiranII EPI.Quartet.Criteria EPI.Mixed.Effective TwoWeights.Applications

theorem same_bounds_093 [Infinite K] (g : EPI.Ten.VeryGeneral v)
    (s : ∀ j, MixedStrip j) (z : StripUpper) :
    (∀ q : TenOrders, (∀ i, 0 < q i) →
      (angle q ≤ 0.000003 ∨ (angle q ≤ 0.000425 ∧
        (500000 ≤ average q ∨ 1581139 ≤ radius (realOrders q) ∨
          ∃ r : ℕ, radius (realOrders q) = r))) → ∀ d : ℕ, Exact093 v q d) ∧
    ∀ w : Ten → ℝ, ∑ i,w i^2 = 1 → ∑ i,(w i-1/EPI.Tail.r)^2 ≤ (0.000425:ℝ)^2 →
      Strict g.inj 1 w := by
  refine ⟨?_,fun _ u h => geometric_strict g.inj
    ((s .large).closed_strict g (RealCap.of_distance u h))⟩
  intro q p h d
  apply exact093_of_formula _ g
  rcases h with a|⟨a,l|l|⟨_,l⟩⟩
  · exact (s .all).complete (strip_iff_all.mp z) ⟨p,a,by simp⟩ d
  · exact (s .large).complete (strip_iff_all.mp z) ⟨p,a,fun _ => .inl l⟩ d
  · exact (s .large).complete (strip_iff_all.mp z) ⟨p,a,fun _ => .inr l⟩ d
  exact (s .large).int_norm p a l d
end

end
end EPI.Incidence.Coble.GeometricNef
