import BiranIIActualOriginalInnerCriticalRanks

/-! II, Theorem A. The jet kernel computes first cohomology. A single lower test gives every upper vanishing on the triangular boundary. -/

namespace BiranII.OriginalInnerCriticalRanks
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFiniteFirstOrdinaryEuler
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra


section
/-! The actual inner H¹ in every nonnegative degree, computed from the jet kernel. No generic assumption on the affine configuration. -/
theorem inner_hOne_rank (p : ι → k × k) (hp : Function.Injective p)
    (n : ι → ℕ) (d : ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    let L := originalFiniteProjectiveWeightedLine p n (d : ℤ)
    Module.Finite k (Cohomology L 1) ∧
      Module.finrank k (Cohomology L 1) + tri (d+1) = planeDim n p (d+1) + jetLength n := by
  intro Y ov L
  let _ : Y.Over (Spec (.of k)) := ov
  have e := actual_original_finite_first_ordinary_nonnegative_euler p hp n d
  refine ⟨e.2.1 1,?_⟩
  have h : eulerCharBelow k Y L 2 = ((d+2).choose 2 : ℤ) - (jetLength n : ℤ) := e.2.2.2 0
  have h₀ : Module.finrank k (Cohomology L 0) = planeDim n p (d+1) :=
    (cohomologyZeroBaseLinearEquiv k Y L).finrank_eq.trans
      (actual_original_inner_hZero_jet_kernel p hp n d)
  have h₂ : (d+2).choose 2 = tri (d+1) := by
    have e₀ : 2 * (d+2).choose 2 = (d+2)*(d+1) :=
      (Nat.two_mul_choose_two (d+2)).trans
        (congrArg (fun x : ℕ => (d+2)*x) (by omega))
    have e₁ : 2 * tri (d+1) = (d+2)*(d+1) := by rw [tri_double]; ring
    omega
  rw [eulerCharBelow_two,h₀,h₂] at h
  omega

theorem inner_hOne_iff (p : ι → k × k) (hp : Function.Injective p)
    (n : ι → ℕ) (d : ℕ) (h : jetLength n ≤ tri (d+1)) :
    Subsingleton (Cohomology (originalFiniteProjectiveWeightedLine p n (d : ℤ)) 1) ↔
      planeExact n p (d+1) := by
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
  let L := originalFiniteProjectiveWeightedLine p n (d : ℤ)
  obtain ⟨f,e⟩ := inner_hOne_rank p hp n d
  have : Module.Finite k (Cohomology L 1) := f
  change Subsingleton (Cohomology L 1) ↔ _
  rw [← Module.finrank_zero_iff (R := k)]
  unfold planeExact
  change Module.finrank k (Cohomology L 1) + tri (d+1) = planeDim n p (d+1) + jetLength n at e
  omega
end

section
/-! Part II, Theorem A, last assertion. A single lower test on the triangular boundary annihilates the actual first cohomology in every degree from r − 1 onwards. -/
theorem inner_square_all (p : ι → k × k) (hp : Function.Injective p)
    (n : ι → ℕ) (r : ℕ) (hn : ∃ i, 0 < n i) (he : jetLength n = tri r) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    Module.finrank k Γ(originalFiniteProjectiveWeightedLine p n ((r : ℤ)-1),⊤) = 0 →
      ∀ d : ℕ, r ≤ d+1 →
        Subsingleton (Cohomology (originalFiniteProjectiveWeightedLine p n (d : ℤ)) 1) := by
  intro Y ov h₀ d hd
  let _ : Y.Over (Spec (.of k)) := ov
  have hc : critical (jetLength n) r := by
    rw [he]
    exact ⟨le_rfl,by rw [tri_step]; omega⟩
  have f := actual_original_inner_critical_ranks p hp n r hn hc h₀ (by omega)
  exact (inner_hOne_iff p hp n d (he.le.trans (tri_mono hd))).mpr (f.2.2 _)

theorem inner_square (p : ι → k × k) (hp : Function.Injective p)
    (n : ι → ℕ) (r : ℕ) (hn : ∃ i, 0 < n i) (he : jetLength n = tri r) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    Module.finrank k Γ(originalFiniteProjectiveWeightedLine p n ((r : ℤ)-1),⊤) = 0 →
      Module.finrank k (Cohomology (originalFiniteProjectiveWeightedLine p n (r : ℤ)) 1) = 0 := by
  intro Y ov h₀
  let _ : Y.Over (Spec (.of k)) := ov
  have : Module.Finite k (Cohomology (originalFiniteProjectiveWeightedLine p n (r : ℤ)) 1) :=
    (inner_hOne_rank p hp n r).1
  exact Module.finrank_zero_iff.mpr (inner_square_all p hp n r hn he h₀ r (Nat.le_succ _))
end

end
end BiranII.OriginalInnerCriticalRanks
