import EPIPaperICommonChainCompletedCharts

/-! I, §7.1. Shears with the prescribed residues preserve and reflect all order tests, including the degree cut at infinity and zero polynomials. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! Read the level in either direction in a sheared frame. No chosen expansion of a chain member is required. -/
open Polynomial EPI.Incidence.Coble.TwoWeights.BinaryFrame
variable {x : K} {p : ℕ → K[X]} {R : Type*} [CommRing R] [IsDomain R]
    {U W : ℕ → ℤ} {H : ℤ} {s : ℚ}

namespace Chart
variable (g : Chart x p n R)

def OrderTest (x : K) (p : ℕ → K[X]) (n : ℕ) (H : ℤ) (U : ℕ → ℤ) : Prop :=
  ∀ i, i ≤ n → (X-C x)^(H-U i).toNat ∣ p i

theorem level_order (h : atLevel g.t H U (scaleCoeff g.top
      (fun i : Fin (n+1) => (g.unit:R) * g.base (p i.val))) ↔ atLevel g.t H W g.coeff) :
    atLevel g.t H W g.coeff ↔ OrderTest x p n H U := by
  rw [← h,scale_bound]
  constructor
  · intro a i hi
    exact (branch_order g.regular g.closed).mp
      (g.unit.isUnit.dvd_mul_left.mp (a ⟨i,Nat.lt_succ_of_le hi⟩))
  · intro a i
    exact g.unit.isUnit.dvd_mul_left.mpr
      ((branch_order g.regular g.closed).mpr (a i (Nat.le_of_lt_succ i.isLt)))

theorem start_iff (h : HasRamp n U s) (hs : 0 < s) (hs' : s < 1) (hf : g.t ∣ g.f) :
    atLevel g.t H U g.coeff ↔ OrderTest x p n H U := by
  obtain ⟨z,hz⟩ := h
  have e := g.same
  rw [write_scale] at e
  exact g.level_order (start_level hz hs hs' g.regular hf e)

theorem second_iff (h : HasRamp n U s) (hs : 0 < s) (hs' : s < 1) (hf : g.t ∣ 1-g.f) :
    atLevel g.t H (revLevel n U) g.coeff ↔ OrderTest x p n H U := by
  obtain ⟨z,hz⟩ := h
  have e := g.same
  rw [write_scale] at e
  exact g.level_order (second_level hz hs hs' g.regular hf e)

theorem fourth_iff (h : HasRamp n U (-s)) (hs : 0 < s) (hs' : s < 1) (hf : g.t ∣ 1+g.f) :
    atLevel g.t H (revLevel n U) g.coeff ↔ OrderTest x p n H U := by
  obtain ⟨z,hz⟩ := h
  have e := g.same
  rw [write_scale] at e
  exact g.level_order (fourth_level hz hs hs' g.regular hf e)

end Chart
end

section
/-! No loss at the fourth point. Include zero polynomials and bounds of either sign. -/
open Polynomial
variable {p : ℕ → K[X]} {U : ℕ → ℤ} {N : ℕ} {H : ℤ}

theorem fourth_degree_iff {q : K[X]} (hN : q.natDegree ≤ N) :
    X^((N:ℤ)-H).toNat ∣ Polynomial.reflect N q ↔
    (q ≠ 0 → (q.natDegree:ℤ) ≤ H) := by
  constructor
  · exact fun h hq => degree_from_fourth hN hq h
  · intro h
    by_cases hq : q = 0
    · rw [hq,reflect_zero]
      exact dvd_zero _
    have he := h hq
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem fourth_test_iff (hN : ∀ i, i ≤ n → (p i).natDegree ≤ N) :
    Chart.OrderTest 0 (backwards N p) n ((N:ℤ)-H) U ↔
      ∀ i, i ≤ n → p i ≠ 0 → ((p i).natDegree:ℤ) ≤ H + U i := by
  unfold Chart.OrderTest
  simp only [map_zero,sub_zero,backwards,← sub_add_eq_sub_sub]
  exact forall_congr' fun i => forall_congr' fun hi => fourth_degree_iff (hN i hi)

theorem common_cap (n : ℕ) (p : ℕ → K[X]) :
    ∃ N : ℕ, ∀ i, i ≤ n → (p i).natDegree ≤ N := by
  refine ⟨(Finset.range (n+1)).sup (fun i => (p i).natDegree),fun i hi => ?_⟩
  exact Finset.le_sup (f:=fun j => (p j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
end

end
end EPI.FastChain
