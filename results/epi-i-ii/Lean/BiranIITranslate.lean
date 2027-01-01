import BiranIISplit

/-! Recentring a plane linear series at any affine point. -/
namespace BiranII
open Module LinearMap Polynomial
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

theorem linePower_bound (a x : K) (n : ℕ) : (linePower a x n).natDegree ≤ n := by
  have h : (X * C x + C a).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans natDegree_X_le)
      (by simp)
  exact (natDegree_pow_le_of_le n h).trans (Nat.mul_one n).le

theorem restrictLine_bound (p w : K × K) (c : Layer K d) :
    (restrictLine p w c).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (Nat.add_le_add (linePower_bound ..) (linePower_bound ..)).trans (rev_total i).le

theorem translated_value (p w : K × K) (c : Lower K d) :
    planeValue (truncatedJet p d d c) w = planeValue c (p+w) := by
  cases d with
  | zero => simp [planeValue]
  | succ d =>
    have h : (planeLine p w c).natDegree ≤ d :=
      natDegree_sum_le_of_forall_le _ _ (fun i _ => (restrictLine_bound p w (c i)).trans
        (Nat.le_of_lt_succ i.isLt))
    have e := planeLine_eval p w c 1
    rw [one_smul,eval_eq_sum_range' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range] at e
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl fun i _ => by
      rw [one_pow,mul_one,planeLine_coeff p w c (d+1) i]

theorem translate_test [Infinite K] (p q : K × K) (c : Lower K d) (m : ℕ) :
    truncatedJet q m d (truncatedJet p d d c) = 0 ↔ truncatedJet (p+q) m d c = 0 := by
  rw [jet_zero_iff,jet_zero_iff]
  simp only [vanishes, translated_value, add_assoc]

end
end BiranII
