import EPI.CobleRepresent

/-! Every mask with one of the allowed five weights has an orthogonal representative of square minus two. Its plane degree lies between zero and four. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

theorem first_bit {m : ℕ} (v : 0 < size m) : weight m (active m) = 1 := by
  unfold active weight
  cases e : (List.finRange 10).find? (bits m) with
  | some i => simp [List.find?_some e]
  | none =>
    have t (i : Ten) : bits m i = false := by
      simpa using List.find?_eq_none.mp e i (List.mem_finRange i)
    have a := sum_weight m
    simp [weight,t] at a
    omega

theorem first_gap {m : ℕ} (v : size m < 10) : weight m (picked m) = 0 := by
  unfold picked weight
  cases e : (List.finRange 10).find? (fun i => !(bits m i)) with
  | some i =>
    have t : bits m i = false := by simpa using List.find?_some e
    simp [t]
  | none =>
    have t (i : Ten) : bits m i = true := by
      simpa using List.find?_eq_none.mp e i (List.mem_finRange i)
    have a := sum_weight m
    simp [weight,t,Ten] at a
    omega

theorem all_bits {m : ℕ} (v : size m = 10) (i : Ten) : weight m i = 1 := by
  have h : ∑ i, (1 - weight m i) = 0 := by
    rw [sum_sub_distrib,sum_weight,v]
    simp [Ten]
  have t (j : Ten) (_ : j ∈ univ) : 0 ≤ 1 - weight m j := by
    unfold weight
    cases bits m j <;> simp
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg t).mp h i (mem_univ _))).symm

theorem rep_bound (m : ℕ) : 0 ≤ (rep m).1 ∧ (rep m).1 ≤ 4 := by
  change 0 ≤ (deg m : ℤ) ∧ (deg m : ℤ) ≤ 4
  unfold deg
  split <;> norm_num

theorem rep_root {m : ℕ} (h : size m = 2 ∨ deg m ≠ 0) : Root (rep m) := by
  rw [show Root (rep m) ↔ Kdot (rep m) = 0 ∧ norm (rep m) = -2 from
    ⟨fun a => ⟨a.orth,a.neg⟩,fun a => ⟨a.1,a.2⟩⟩,k_formula,norm_formula,sum_rep,sum_square]
  change (size m : ℤ)+adjust m - 3*(deg m:ℤ) = 0 ∧
    (deg m:ℤ)^2 - ((size m:ℤ) + (2 * weight m (index m) * adjust m + adjust m ^ 2)) = -2
  have w : size m = 2 ∨ size m = 3 ∨ size m = 6 ∨ size m = 7 ∨ size m = 10 := by
    rcases h with h|h
    · exact .inl h
    unfold deg at h
    split at h <;> omega
  rcases w with e|e|e|e|e
  · have a := first_bit (show 0 < size m by omega)
    norm_num [e,index,adjust,deg,a]
  · norm_num [e,index,adjust,deg]
  · norm_num [e,index,adjust,deg]
  · have a := first_gap (show size m < 10 by omega)
    norm_num [e,index,adjust,deg,a]
  norm_num [e,index,adjust,deg,all_bits e]

end
end EPI.Incidence.Coble
