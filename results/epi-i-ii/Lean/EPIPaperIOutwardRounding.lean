import EPIPaperIDirectionalEmptyTests

/-! Nefness of a single nonnegative unit direction amounts to
emptiness of arbitrarily large outward roundings. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w : ι → ℝ}

theorem unit_le_one (s : (∑ i, w i ^ 2) = 1) (i : ι) : w i ≤ 1 := by
  have h := Finset.single_le_sum (f:=fun j => w j^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [s] at h
  nlinarith

theorem outward_near (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1) (t : ℕ) (i : ι) :
    ((t:ℝ)+1)*w i ≤ outward w t i ∧ ((t:ℝ)+2)*w i ≤ (outward w t i:ℝ)+1 := by
  have b := unit_le_one s i
  have l := (outward_lt u t i).1
  constructor <;> linarith

theorem outward_length (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1) (t : ℕ) :
    tri (t+1) ≤ jetLength (outward w t) := by
  have q : ((t:ℝ)+1)*(t+2) ≤ ∑ i, (outward w t i:ℝ)*(outward w t i+1) := by
    calc
      _ = ∑ i, ((t:ℝ)+1)*(t+2)*w i^2 := by rw [← Finset.mul_sum,s,mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        obtain ⟨a,b⟩ := outward_near u s t i
        exact (show ((t:ℝ)+1)*(t+2)*w i^2 = ((t:ℝ)+1)*w i*(((t:ℝ)+2)*w i)
          by ring).trans_le (mul_le_mul a b (mul_nonneg (by positivity) (u i)) (by positivity))
  suffices h : 2*tri (t+1) ≤ 2*jetLength (outward w t) by omega
  rw [jet_double,tri_double]
  exact_mod_cast q

theorem all_of_positive (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1)
    (v : positive p w) (t : ℕ) : planeDim (outward w t) p (t+1) = 0 := by
  by_contra! z
  have l := v _ _ (Nat.pos_of_ne_zero z)
  have q : (t:ℝ)+1 ≤ ∑ i, w i*outward w t i := by
    calc
      _ = ∑ i, ((t:ℝ)+1)*w i^2 := by rw [← Finset.mul_sum,s,mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [pow_two,← mul_assoc,mul_comm _ (w i)]
        exact mul_le_mul_of_nonneg_left (outward_near u s t i).1 (u i)
  linarith

theorem tests_iff (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1) :
    tests p w ↔ positive p w :=
  ⟨positive_of_tests u s,fun h M => ⟨M,le_rfl,all_of_positive u s h M⟩⟩

theorem of_outward_exact (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1)
    (q : ∀ M : ℕ, ∃ t ≥ M, planeExact (outward w t) p (t+1)) :
    positive p w := by
  apply positive_of_tests u s
  intro M
  obtain ⟨t,l,h⟩ := q M
  exact ⟨t,l,h.trans (Nat.sub_eq_zero_of_le (outward_length u s t))⟩

end
end EPI.Directional
