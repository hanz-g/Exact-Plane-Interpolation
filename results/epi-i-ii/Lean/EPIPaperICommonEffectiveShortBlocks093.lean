import EPI.TailDiscrepancy

/-! Ten rational centres for a discrepancy estimate on the smaller interval. For Paper I, Lemma
B.3, see EPIPaperICommonAppendixPowers094. -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset

section
/-! For b ≥ 13500 and 0.404 ≤ z ≤ 0.415 the absolute discrepancy is at most 0.032. -/
/-- Each rational controls a closed interval. Passing the right endpoint
directly to the next interval avoids a table of rounded cutoffs. -/
theorem short_blocks {n : ℕ} (b : 13500 ≤ n) {z : ℝ}
    (lo : 0.404 ≤ z) (hi : z ≤ 0.415) : |discrepancy n z| ≤ 0.032 := by
  let d (q : ℕ) := (0.064 - 1/(q:ℝ))/(q-1) - 1/13500
  have step (p q : ℕ) (c : Nat.Coprime p q) (a : 1 < q)
      (l : (p:ℝ)/q-d q ≤ z)
      (next : (p:ℝ)/q+d q < z → |discrepancy n z| ≤ 0.032) :
      |discrepancy n z| ≤ 0.032 := by
    rcases le_or_gt z ((p:ℝ)/q+d q) with t|t
    · refine (discrepancy_bound c (by omega) (by omega : 0 < n) z).trans ?_
      have r : 1/(n:ℝ) ≤ 1/13500 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast b)
      have k : |z-(p:ℝ)/q| ≤ d q := abs_le.mpr ⟨by linarith only [l],by linarith only [t]⟩
      have v : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast a)
      unfold d at k
      have f := (le_div_iff₀ v).mp (le_trans (add_le_add k r) (sub_add_cancel _ _).le)
      rw [show (1:ℝ)/(2*q) = (1/q)/2 by ring]
      linarith only [f]
    exact next t
  refine step 17 42 (by decide) (by decide) (le_trans (by norm_num [d]) lo) (fun h0 => ?_)
  refine step 13 32 (by decide) (by decide) (le_trans (by norm_num [d]) h0.le) (fun h1 => ?_)
  refine step 11 27 (by decide) (by decide) (le_trans (by norm_num [d]) h1.le) (fun h2 => ?_)
  refine step 9 22 (by decide) (by decide) (le_trans (by norm_num [d]) h2.le) (fun h3 => ?_)
  refine step 16 39 (by decide) (by decide) (le_trans (by norm_num [d]) h3.le) (fun h4 => ?_)
  refine step 44 107 (by decide) (by decide) (le_trans (by norm_num [d]) h4.le) (fun h5 => ?_)
  refine step 7 17 (by decide) (by decide) (le_trans (by norm_num [d]) h5.le) (fun h6 => ?_)
  refine step 26 63 (by decide) (by decide) (le_trans (by norm_num [d]) h6.le) (fun h7 => ?_)
  refine step 12 29 (by decide) (by decide) (le_trans (by norm_num [d]) h7.le) (fun h8 => ?_)
  refine step 27 65 (by decide) (by decide) (le_trans (by norm_num [d]) h8.le) (fun h9 => ?_)
  exact False.elim ((not_lt_of_ge (le_trans hi (by norm_num [d]))) h9)

/-- The same discrepancy bound for the average of the first b fractional parts. -/
theorem lemma_C_3 {b : ℕ} (n : 13500 ≤ b) {z : ℝ} (lo : 0.404 ≤ z) (hi : z ≤ 0.415) :
    |(∑ i ∈ range b, Int.fract (((i:ℝ)+1)*z))/(b:ℝ) - 1/2| ≤ 0.032 := by
  have b₀ : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : ∀ i : ℕ, ((i:ℝ)+1)*z = z+i*z := fun _ => by ring
  simp_rw [e]
  have y := short_blocks n lo hi
  rw [discrepancy,drift,sub_div,show (b:ℝ)/2/b=1/2 by field_simp] at y
  exact y
end

end
end EPI.Mixed.Effective
