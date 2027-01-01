import EPI.QuartetGluing

/-! Paper II, Theorem 9.2. The disjoint-pair minimum without a maximal-rank hypothesis. -/
namespace EPI.Quartet.Cluster
noncomputable section
set_option autoImplicit false
open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Module BiranII
variable {K V U I : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I] [Fintype I] [FiniteDimensional K V] [FiniteDimensional K U]

def disjointBound (X Y : Finset (Odd q)) :=
  (k C q F - kX C q F X) + (z C q F - zY C q F Y) + spare (capacity q) X Y

def possibleBounds : Set ℕ :=
  {a | ∃ X Y, Disjoint X Y ∧ disjointBound C q F X Y = a}

def oddMinimum := sInf (possibleBounds C q F)

omit [FiniteDimensional K V] [FiniteDimensional K U] in
theorem odd_minimum : IsLeast (possibleBounds C q F) (oddMinimum C q F) := by
  have h : (possibleBounds C q F).Nonempty :=
    ⟨_, ∅, ∅, by simp, rfl⟩
  exact ⟨Nat.sInf_mem h,fun _ e => Nat.sInf_le e⟩

variable [CharZero K]

theorem allocate_iff {a : ℕ} :
    a ≤ oddMinimum C q F ↔
    ∃ x : Odd q → ℕ, x ≤ capacity q ∧ ∑ i, x i = a ∧
      EPI.Matching.Fits (fun i => vectors K (inputCoeff C q F i)) x ∧
      EPI.Matching.Fits (fun i => vectors K (outputCoeff C q F i)) x := by
  rw [funext (input_vectors C q F),funext (output_vectors C q F)]
  unfold EPI.Matching.Fits
  rw [space_counts]
  have u : ∀ X, size (fun i => LinearMap.range (restriction C q F i).dualMap) X =
      k C q F - kX C q F X := rank_P C q F
  have v : ∀ Y, size (fun i => LinearMap.range (projected C q F i)) Y =
      z C q F - zY C q F Y := rank_Q C q F
  simp_rw [u,v]
  have l := odd_minimum C q F
  constructor
  · exact fun h X Y d => h.trans (l.2 ⟨X,Y,d,rfl⟩)
  intro h
  obtain ⟨X,Y,d,e⟩ := l.1
  exact (h X Y d).trans_eq e

theorem test_iff_minimum : OddTest C q F ↔ min (k C q F) (z C q F) ≤ oddMinimum C q F := by
  rw [odd_counts,allocate_iff,funext (input_vectors C q F),funext (output_vectors C q F)]
  have u : ∀ X, size (fun i => LinearMap.range (restriction C q F i).dualMap) X =
      k C q F - kX C q F X := rank_P C q F
  have v : ∀ Y, size (fun i => LinearMap.range (projected C q F i)) Y =
      z C q F - zY C q F Y := rank_Q C q F
  simp only [Counts,EPI.Matching.Fits,u,v]

end
end EPI.Quartet.Cluster
