import BiranIIConductor

/-! A constructive version of Corollary 4.1. The numerical semigroup
    is the exact scope of the rule, not an obstruction to other proofs. -/
namespace BiranII
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
  (d : ι → ℕ) (h : ∀ i, hasCone K (d i+1))

omit [Fintype ι] in
include h in
theorem reachable_plus (r : ℕ) (hr : hasCone K (r+1)) (i : ι) (m : ℕ) :
    hasCone K (r+d i*m+1) := by
  induction m with
  | zero => simpa using hr
  | succ m ih =>
    rw [Nat.mul_succ,← add_assoc,add_assoc _ (d i)]
    exact step_cone K ih (h i) (Nat.succ_pos _)

include h in
theorem reachable_cone (n : ℕ) (hn : attainable d n) :
    hasCone K (n+1) := by
  classical
  obtain ⟨m,rfl⟩ := hn
  have e (s : Finset ι) : hasCone K ((∑ i ∈ s,d i*m i)+1) := by
    induction s using Finset.induction_on with
    | empty => simpa using seed_one K
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm (d i*m i)]
      exact reachable_plus d h _ ih i (m i)
  exact e Finset.univ

include h in
theorem large_cones [Nonempty ι] (hpos : ∀ i, 0 < d i)
    (hg : ∀ b, (∀ i, b ∣ d i) → b = 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → hasCone K n := by
  obtain ⟨M,hM⟩ := (gcd_one_iff d hpos).mp hg
  refine ⟨M+1,fun n hn => ?_⟩
  have g := reachable_cone d h (n-1) (hM _ (by omega))
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at g
end
end BiranII
