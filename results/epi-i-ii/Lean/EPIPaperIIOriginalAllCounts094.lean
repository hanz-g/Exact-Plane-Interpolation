import EPIPaperIITransportFixedBlowups
import BiranIICountCones

/-! Paper II, Corollary 4.1. Track the allowed replacement operations explicitly.
The necessity concerns the counts reached by these operations alone.
A single sequence of marked projective blowups works for all inputs. -/
namespace BiranII.Transport
noncomputable section
set_option autoImplicit false
universe u v

variable {ι : Type v} (d : ι → ℕ)

/-- Each seed has size `d i + 1`. A step replaces one leaf by that seed. -/
inductive Obtained : ℕ → Prop
  | single : Obtained 1
  | step {n : ℕ} (h : Obtained n) (i : ι) : Obtained (n + d i)

variable [Fintype ι]

theorem obtained_iff (n : ℕ) : Obtained d (n + 1) ↔ attainable d n := by
  constructor
  · intro h
    have f (m : ℕ) (a : Obtained d m) : attainable d (m - 1) ∧ 0 < m := by
      induction a with
      | single => exact ⟨attainable_zero d, Nat.zero_lt_one⟩
      | @step m _ i ih =>
        rw [show m + d i - 1 = m - 1 + d i by omega]
        exact ⟨attainable_add d ih.1 (attainable_seed d i), by omega⟩
    exact (f _ h).1
  · rintro ⟨a, rfl⟩
    classical
    have f (s : Finset ι) : Obtained d ((∑ i ∈ s, d i * a i) + 1) := by
      induction s using Finset.induction_on with
      | empty => simpa using (Obtained.single (d := d))
      | @insert i s hi ih =>
        have g (k : ℕ) : Obtained d ((∑ j ∈ s, d j * a j) + 1 + d i * k) := by
          induction k with
          | zero => simpa using ih
          | succ k h => rw [Nat.mul_succ, ← add_assoc]; exact h.step i
        rw [Finset.sum_insert hi, add_assoc, add_comm]
        exact g (a i)
    exact f Finset.univ

variable (K : Type u) [Field K] [CharZero K]

def HasAt {n : ℕ} (p : Fin n → K × K) : Prop :=
  ∃ X : Set (Fin n → ℝ), surfaceCone p X

theorem hasAt_iff {n : ℕ} (p : Fin n → K × K) (hp : fullLocus p) :
    HasAt K p ↔ hasCone K n := by
  unfold HasAt hasCone
  exact exists_congr (cone_iff hp.2)

/-- The very general loci can be chosen before the cone or the replacement sizes. -/
theorem all_counts_094 [Uncountable K] :
    ∃ p : ∀ n : ℕ, Fin n → K × K, (∀ n, fullLocus (p n)) ∧
      ((∀ n, 10 ≤ n → n ≤ 18 → HasAt K (p n)) → ∀ n, 10 ≤ n → HasAt K (p n)) ∧
      ∀ (I : Type v) [Fintype I] [Nonempty I] (a : I → ℕ),
        (∀ i, 0 < a i) → (∀ i, HasAt K (p (a i + 1))) →
        (∀ n, Obtained a (n + 1) → HasAt K (p (n + 1))) ∧
        ((∃ N : ℕ, ∀ n, N ≤ n → Obtained a n ∧ HasAt K (p n)) ↔
          ∀ b : ℕ, (∀ i, b ∣ a i) → b = 1) := by
  choose p hp using fun n : ℕ => choose_marking K (Fin n)
  have h (n : ℕ) := hasAt_iff K (p n) (hp n)
  refine ⟨p,hp,?_,?_⟩
  · intro t n hn
    exact (h n).mpr (seed_ten K (fun m l u => (h m).mp (t m l u)) n hn)
  · intro I _ _ a ha cones
    have step (n : ℕ) (b : Obtained a (n + 1)) : HasAt K (p (n + 1)) :=
      (h _).mpr (reachable_cone a (fun i => (h _).mp (cones i)) n ((obtained_iff a n).mp b))
    refine ⟨step, ?_⟩
    rw [gcd_one_iff a ha]
    constructor
    · rintro ⟨N, e⟩
      exact ⟨N,fun n hn => (obtained_iff a n).mp (e _ (Nat.le_succ_of_le hn)).1⟩
    · rintro ⟨N, e⟩
      refine ⟨N+1,?_⟩
      rintro (_ | n) hn
      · omega
      · have b := (obtained_iff a n).mpr (e n (by omega))
        exact ⟨b,step n b⟩
end
end BiranII.Transport
