import BiranIIColonPowers

/-! Descent from two principal localizations inside a common fraction
field. No factoriality of A and no assumed polynomial representative. -/
namespace BiranII
noncomputable section
variable {A L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [IsFractionRing A L] {f g : A}

theorem fraction_pair_descent (hf : f ≠ 0) (h : ∀ a : A, f ∣ a * g → f ∣ a)
    (z : L) (m n : ℕ) (a b : A)
    (ha : z * algebraMap A L f ^ m = algebraMap A L a)
    (hb : z * algebraMap A L g ^ n = algebraMap A L b) :
    ∃! t : A, algebraMap A L t = z := by
  have he : a * g ^ n = f ^ m * b := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
    ring
  obtain ⟨t, ht⟩ := colon_both_powers hf h m n a ⟨b, he⟩
  have hn : algebraMap A L f ≠ 0 := fun e => hf (IsFractionRing.to_map_eq_zero_iff.mp e)
  have htz : algebraMap A L t = z := by
    apply mul_right_cancel₀ (pow_ne_zero m hn)
    rw [ha, ht, map_mul, map_pow, mul_comm]
  exact ⟨t, htz, fun y hy => IsFractionRing.injective A L (hy.trans htz.symm)⟩

end
end BiranII
