import EPIPaperIActualInitialWeightIdealVeronese
import Mathlib.RingTheory.Regular.RegularSequence

/-! A one-variable division for the original weighted ideals: remove the coefficient at x^0 and lower the weight by ν. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open RingTheory.Sequence
open scoped Pointwise
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] (x t : R)


theorem initialWeightIdeal_mul_le (ν v w : ℕ) :
    initialWeightIdeal x t ν v * initialWeightIdeal x t ν w ≤ initialWeightIdeal x t ν (v+w) := by
  unfold initialWeightIdeal
  rw [Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨a,b,r,rfl⟩,_,⟨c,d,s,rfl⟩,rfl⟩
  exact Ideal.subset_span ⟨a+c,b+d,by rw [Nat.mul_add]; omega,by
    rw [pow_add,pow_add]; exact mul_mul_mul_comm _ _ _ _⟩

theorem weight_parameter (ν w : ℕ) : t^w ∈ initialWeightIdeal x t ν w :=
  Ideal.subset_span ⟨0,w,by simp,by simp⟩

theorem weight_divide (ν w : ℕ) {b : R} (hb : b ∈ initialWeightIdeal x t ν w) :
    ∃ z ∈ initialWeightIdeal x t ν (w-ν), ∃ y : R, b = x*z + t^w*y := by
  have le : initialWeightIdeal x t ν w ≤
      Ideal.span {x} * initialWeightIdeal x t ν (w-ν) ⊔ Ideal.span {t^w} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨(_|i),k,e,rfl⟩
    · apply Submodule.mem_sup_right
      rw [pow_zero,one_mul]
      exact Ideal.mem_span_singleton.mpr (pow_dvd_pow t (by simpa using e))
    apply Submodule.mem_sup_left
    rw [pow_succ',mul_assoc]
    rw [Nat.mul_succ] at e
    exact Ideal.mem_span_singleton_mul.mpr ⟨_,monomial_mem_initialWeightIdeal x t ν
      (w-ν) i k (by omega),rfl⟩
  obtain ⟨u,f,v,g,w'⟩ := Submodule.mem_sup.mp (le hb)
  obtain ⟨z,h,rfl⟩ := Ideal.mem_span_singleton_mul.mp f
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp g
  exact ⟨z,h,y,w'.symm⟩

theorem weight_pair_cancel (hreg : IsWeaklyRegular R [x,t]) (r : ℕ) {b z : R}
    (h : t^r * b = x*z) : ∃ u, b = x*u ∧ t^r*u = z := by
  obtain ⟨hx,ht⟩ := (isWeaklyRegular_cons_iff R x [t]).mp hreg
  rw [isWeaklyRegular_singleton_iff] at ht
  let p := x • (⊤ : Submodule R R)
  have v : t^r • (Submodule.Quotient.mk b : R ⧸ p) = 0 := by
    rw [← Submodule.Quotient.mk_smul,smul_eq_mul,h]
    exact (Submodule.Quotient.mk_eq_zero p).mpr ⟨z,Submodule.mem_top,rfl⟩
  obtain ⟨u,_,d⟩ := (Submodule.Quotient.mk_eq_zero p).mp ((ht.pow r).right_eq_zero_of_smul v)
  change x*u = b at d
  refine ⟨u,d.symm,hx ?_⟩
  change x * (t^r * u) = x*z
  rw [mul_left_comm,d,h]

end EPIPaperI.ActualInitialWeightIdeals
