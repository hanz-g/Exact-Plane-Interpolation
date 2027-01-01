import EPIPaperIActualInitialWeightIdeals
import Mathlib.RingTheory.Ideal.Operations

/-! A single recursion gives every residue class of weighted ideals, including the two Veronese identities used for the global comparison. -/
namespace EPIPaperI.ActualInitialWeightIdeals
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] (x t : R)

theorem initialWeightIdeal_antitone (ν : ℕ) : Antitone (initialWeightIdeal x t ν) := by
  intro v w a
  refine Ideal.span_mono ?_
  rintro _ ⟨h,k,b,rfl⟩
  exact ⟨h,k,a.trans b,rfl⟩

theorem weight_small (ν r : ℕ) (p : r ≤ ν) :
    initialWeightIdeal x t ν r = Ideal.span {x,t^r} := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨(_|h),k,e,rfl⟩
    · rw [pow_zero,one_mul]
      rw [Nat.mul_zero,Nat.zero_add] at e
      exact Ideal.mem_of_dvd _ (pow_dvd_pow t e) (Ideal.subset_span (by simp))
    rw [pow_succ]
    exact Ideal.mem_of_dvd _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (Ideal.subset_span (by simp))
  refine Ideal.span_le.mpr ?_
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl|h
  · exact Ideal.subset_span ⟨1,0,by simpa using p,by simp⟩
  exact Ideal.subset_span ⟨0,r,by simp,by rw [Set.mem_singleton_iff.mp h];simp⟩

theorem weight_step (ν w : ℕ) :
    initialWeightIdeal x t ν (w+ν) =
      initialWeightIdeal x t ν w * Ideal.span {x,t^ν} := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨(_|h),k,e,rfl⟩
    · rw [Nat.mul_zero,Nat.zero_add] at e
      have p := monomial_mem_initialWeightIdeal x t ν w 0 (k-ν) (by omega)
      rw [← show k-ν+ν = k by omega,pow_add,← mul_assoc]
      exact Ideal.mul_mem_mul p (Ideal.subset_span (by simp))
    rw [Nat.mul_succ] at e
    rw [pow_succ,mul_right_comm]
    exact Ideal.mul_mem_mul (monomial_mem_initialWeightIdeal x t ν w h k (by omega))
      (Ideal.subset_span (by simp))
  unfold initialWeightIdeal
  rw [Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨h,k,e,rfl⟩,y,d,rfl⟩
  change x^h * t^k * y ∈ initialWeightIdeal x t ν (w+ν)
  rcases Set.mem_insert_iff.mp d with rfl|p
  · rw [mul_right_comm,← pow_succ]
    exact Ideal.subset_span ⟨h+1,k,by rw [Nat.mul_succ];omega,rfl⟩
  rw [Set.mem_singleton_iff.mp p,mul_assoc,← pow_add]
  exact Ideal.subset_span ⟨h,k+ν,by omega,rfl⟩

theorem weight_block (ν m r : ℕ) (h : r ≤ ν) :
    initialWeightIdeal x t ν (ν*m+r) = Ideal.span {x,t^r} * Ideal.span {x,t^ν} ^ m := by
  induction m with
  | zero => simpa using weight_small x t ν r h
  | succ m ih => rw [Nat.mul_succ,add_right_comm,weight_step,ih,pow_succ,mul_assoc]

theorem initialWeightIdeal_block_power_eq (ν m : ℕ) :
    initialWeightIdeal x t ν (ν*m) = Ideal.span {x,t^ν} ^ m := by
  have p : (Ideal.span {x,1} : Ideal R) = ⊤ :=
    top_unique fun u _ => Ideal.mem_of_dvd _ (one_dvd u) (Ideal.subset_span (by simp))
  simpa [p] using weight_block x t ν m 0 (Nat.zero_le _)

theorem initialWeightIdeal_block_next_eq (ν m : ℕ) (hν : 0 < ν) :
    initialWeightIdeal x t ν (ν*m+1) = Ideal.span {x,t} * Ideal.span {x,t^ν} ^ m := by
  simpa using weight_block x t ν m 1 hν

end EPIPaperI.ActualInitialWeightIdeals
