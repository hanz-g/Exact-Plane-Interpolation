import BiranIICounts

/-! An elementary conductor proof by the smallest positive difference.
    No separate Frobenius bound or gcd library is needed. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι] (d : ι → ℕ)

theorem tail_of_consecutive {a : ℕ} (ha : attainable d a) (hb : attainable d (a+1)) :
    ∀ n, a*a ≤ n → attainable d n := by
  intro n hn
  rcases Nat.eq_zero_or_pos a with h|h
  · subst a
    simpa using attainable_mul d n hb
  have e := Nat.mod_lt n h
  have f := (Nat.le_div_iff_mul_le h).mpr hn
  let q := n/a
  let r := n%a
  have l : r ≤ q := e.le.trans f
  have u : n = a*(q-r)+(a+1)*r := by
    rw [add_mul,one_mul,← add_assoc,← mul_add,Nat.sub_add_cancel l]
    exact (Nat.div_add_mod n a).symm
  rw [u]
  exact attainable_add d (attainable_mul d _ ha) (attainable_mul d _ hb)

theorem gcd_one_iff [Nonempty ι] (h : ∀ i, 0 < d i) :
    (∀ b, (∀ i, b ∣ d i) → b = 1) ↔ ∃ M : ℕ, ∀ n, M ≤ n → attainable d n := by
  constructor
  · intro g
    obtain ⟨n,⟨_,a,ha,hb⟩,e⟩ := difference_least d h
    rw [g n e] at hb
    exact ⟨_,tail_of_consecutive d ha hb⟩
  · rintro ⟨M,hM⟩ b g
    have e := attainable_dvd d b g M (hM M le_rfl)
    have f := attainable_dvd d b g (M+1) (hM _ (Nat.le_succ _))
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right e).mpr f)
end
end BiranII
