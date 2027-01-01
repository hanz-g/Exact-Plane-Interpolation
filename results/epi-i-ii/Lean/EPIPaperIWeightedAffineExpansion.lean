import EPIPaperIAllowedCoordinates

/-! The transition on the layer of weight w is the usual
degree-⌊w/q⌋ binomial transition, including incomplete top blocks.
The identity holds before passage to the residue of the curve. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

def entry (c z : A) (j i : ℕ) : A :=
  c^i * z^(j-i) * (j.choose i : A)

def shift {m : ℕ} (c z : A) (v : Fin m → A) (i : Fin m) : A :=
  ∑ j, v j * entry c z j.val i.val

theorem column (x t c z : A) (hq : 0 < q) (w : ℕ) (j : Fin (w/q+1)) :
    (c*x+t^q*z)^j.val * t^(w-q*j.val) =
    ∑ i : Fin (w/q+1), entry c z j.val i.val * (x^i.val*t^(w-q*i.val)) := by
  let E := fun i => entry c z j.val i * (x^i*t^(w-q*i))
  change _ = ∑ i : Fin (w/q+1), E i.val
  rw [Fin.sum_univ_eq_sum_range E]
  have m : q*j.val ≤ w := by
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le hq]
    exact Nat.le_of_lt_succ j.isLt
  have eq : ∑ i ∈ Finset.range (j.val+1), E i = ∑ i ∈ Finset.range (w/q+1), E i := by
    apply Finset.sum_subset (Finset.range_mono j.isLt)
    intro i _ hi
    have h : j.val < i := by rw [Finset.mem_range] at hi; omega
    simp only [E,entry,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,zero_mul]
  rw [← eq,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have e : w-q*i = q*(j.val-i)+(w-q*j.val) := by
    have := Nat.mul_le_mul_left q le
    rw [Nat.mul_sub]; omega
  dsimp only [E,entry]
  rw [e,pow_add,pow_mul]
  ring

theorem weighted_change (x t c z : A) (hq : 0 < q) (w : ℕ) (v : Fin (w/q+1) → A) :
    weightedSum (c*x+t^q*z) t q w v = weightedSum x t q w (shift c z v) := by
  change ∑ j, v j * ((c*x+t^q*z)^j.val*t^(w-q*j.val)) =
    ∑ i, shift c z v i * (x^i.val*t^(w-q*i.val))
  simp_rw [column x t c z hq w,shift,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end
end EPI.Incidence.Coble.TwoWeights
