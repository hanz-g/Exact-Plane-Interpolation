import BiranIIStalk

/-! For regular functions the stalk order and membership in an
    ordinary power of the point ideal agree, with no smoothness input. -/
namespace BiranII
noncomputable section
variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra A L] (p : A →ₐ[K] K)

theorem cancel_unit_power {b : A} (hb : p b ≠ 0) (n : ℕ) (a : A)
    (h : a*b ∈ atPoint p ^ n) : a ∈ atPoint p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := ih (Ideal.pow_le_pow_right (Nat.le_succ n) h)
    have he : algebraMap K A (p b) - b ∈ atPoint p := by
      rw [mem_atPoint,map_sub,p.commutes]
      exact sub_self (p b)
    have hx : a * (algebraMap K A (p b) - b) ∈ atPoint p ^ (n+1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul ha he
    have g := add_mem hx h
    rw [mul_sub,sub_add_cancel] at g
    have d := Ideal.mul_mem_right (algebraMap K A ((p b)⁻¹)) _ g
    rwa [mul_assoc,← map_mul,mul_inv_cancel₀ hb,map_one,mul_one] at d

theorem stalk_power [IsFractionRing A L] (a : A) (n : ℕ) :
    stalkOrder p n (algebraMap A L a) ↔ a ∈ atPoint p ^ n := by
  refine ⟨?_,stalk_regular p⟩
  rintro ⟨c,b,hc,hb,e⟩
  rw [← map_mul] at e
  rw [← IsFractionRing.injective A L e] at hc
  exact cancel_unit_power p hb n a hc

end
end BiranII
