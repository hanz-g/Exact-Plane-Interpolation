import BiranIIReesChart

/-! Colon identities in a domain. The input says that multiplication by
g is injective on A/(f); it does not assert that (f) is a prime ideal. -/
namespace BiranII
noncomputable section
variable {A : Type*} [CommRing A] [IsDomain A] {f g : A}

omit [IsDomain A] in
theorem colon_right_power (h : ∀ a : A, f ∣ a * g → f ∣ a) (a : A) (n : ℕ)
    (hd : f ∣ a * g ^ n) : f ∣ a := by
  induction n with
  | zero => simpa only [pow_zero, mul_one] using hd
  | succ n ih =>
    rw [pow_succ, ← mul_assoc] at hd
    exact ih (h _ hd)

theorem colon_both_powers (hf : f ≠ 0) (h : ∀ a : A, f ∣ a * g → f ∣ a)
    (m n : ℕ) (a : A) (hd : f ^ m ∣ a * g ^ n) : f ^ m ∣ a := by
  induction m generalizing a with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ m ih =>
    obtain ⟨c, hc⟩ := hd
    rw [pow_succ', mul_assoc] at hc
    obtain ⟨b, hb⟩ := colon_right_power h a n ⟨_, hc⟩
    rw [hb, mul_assoc] at hc
    have hd' : f ^ m ∣ b * g ^ n := ⟨c, mul_left_cancel₀ hf hc⟩
    obtain ⟨t, ht⟩ := ih b hd'
    exact ⟨t, by rw [hb, ht, pow_succ', mul_assoc]⟩

end
end BiranII
