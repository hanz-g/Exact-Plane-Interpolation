import EPIPaperIAffineTransitionLaw

/-! An arbitrary descending sequence of ideals determines intrinsic jet
conditions for the triangular affine transition. This treats the fast
and slow profiles at once, over the local ring and over its quotients. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

variable {m : ℕ}

def filtered (I : ℕ → Ideal A) (m : ℕ) : Submodule A (Fin (m+1) → A) where
  carrier := {v : Fin (m+1) → A | ∀ i : Fin (m+1), v i ∈ I i.val}
  zero_mem' := fun i => Ideal.zero_mem (I i.val)
  add_mem' := fun ha hb i => Ideal.add_mem _ (ha i) (hb i)
  smul_mem' := fun a _ ha i => Ideal.mul_mem_left _ a (ha i)

theorem shift_mem {I : ℕ → Ideal A} (dec : Antitone I) (c z : A)
    {v : Fin (m+1) → A} (h : v ∈ filtered I m) : shift c z v ∈ filtered I m := by
  intro i
  apply Submodule.sum_mem
  intro j _
  by_cases e : i.val ≤ j.val
  · exact Ideal.mul_mem_right _ _ ((dec e) (h j))
  · simp only [entry,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge e),Nat.cast_zero,mul_zero]
    exact Ideal.zero_mem _

theorem unshift (c : Aˣ) (z : A) (v : Fin (m+1) → A) :
    shift (↑c⁻¹ : A) (-(↑c⁻¹ : A)*z) (shift (c : A) z v) = v := by
  rw [shift_comp,Units.mul_inv,← mul_assoc,mul_neg,Units.mul_inv,neg_one_mul,neg_add_cancel,shift_id]

theorem shift_equiv (c : Aˣ) (z : A) (m : ℕ) :
    Function.Bijective (shift (m:=m+1) (c : A) z) := by
  have inv : Function.LeftInverse (shift (↑c⁻¹ : A) (-(↑c⁻¹ : A)*z))
      (shift (m:=m+1) (c : A) z) := unshift c z
  have inv' : Function.RightInverse (shift (↑c⁻¹ : A) (-(↑c⁻¹ : A)*z))
      (shift (m:=m+1) (c : A) z) := by
    intro v
    rw [shift_comp,Units.inv_mul,neg_mul,add_neg_cancel,shift_id]
  exact ⟨inv.injective,inv'.surjective⟩

theorem shift_iff {I : ℕ → Ideal A} (dec : Antitone I) (c : Aˣ) (z : A)
    (v : Fin (m+1) → A) : shift (c : A) z v ∈ filtered I m ↔ v ∈ filtered I m := by
  refine ⟨fun h => ?_,shift_mem dec _ _⟩
  have r := shift_mem dec (↑c⁻¹ : A) (-(↑c⁻¹ : A)*z) h
  rw [unshift] at r
  exact r

theorem shift_last (c z : A) (v : Fin (m+1) → A) :
    shift c z v (Fin.last m) = v (Fin.last m) * c^m := by
  unfold shift
  rw [Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)]
  · simp [entry]
  · intro j _ hj
    have h : j.val < (Fin.last m).val := by
      exact (Fin.lt_last_iff_ne_last.mpr hj)
    simp only [entry,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]

theorem mono_order (p q a b : ℕ) : Monotone (order q p a b) := by
  intro i j e
  exact Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.mul_le_mul_left q
    (Nat.sub_le_sub_left e a))) _

end
end EPI.Incidence.Coble.TwoWeights
