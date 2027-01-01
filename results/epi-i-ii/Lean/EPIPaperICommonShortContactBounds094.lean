import EPIPaperIShortContactProfiles

/-! I, §3. Invariant speed bounds and the unique possible loss at the last floor. -/

namespace EPI.Incidence.Coble.ShortContact
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights
variable {F : ℕ → ℕ} {a b p q P Q i j : ℕ}

section
/-! Paper I §3. Which speed bounds are preserved by shortening the arc? -/
/-- An integer lower cut at any of the indices is invariant. -/
theorem Inside.lower (h : Inside F b p q) (g : Inside F b P Q)
    (pos : 0 < j) (le : j ≤ b) (cut : i*q < p*j) : i*Q < P*j := by
  have hi : i < F j + 1 := Nat.lt_of_mul_lt_mul_right (cut.trans (h.2 j pos le).2)
  exact (Nat.mul_le_mul_right Q (Nat.le_of_lt_succ hi)).trans_lt (g.2 j pos le).1

theorem Inside.speed (h : Inside F b p q) (g : Inside F b P Q)
    (hb : 3 ≤ b) (lo : q < p*3) (hi : p*2 < q) (cap : p*b < (a-1)*q) :
    Q < P*3 ∧ P*2 < Q ∧ P*b < (a-1)*Q := by
  have e : 1*Q < P*3 := h.lower g (by decide) hb (by simpa using lo)
  have f : F 2 < 1 := Nat.lt_of_mul_lt_mul_right
    ((h.2 2 (by decide) (by omega)).1.trans (by simpa using hi : p*2 < 1*q))
  exact ⟨by simpa using e,by simpa [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ f)] using
    (g.2 2 (by decide) (by omega)).2, h.upper g (by omega) cap⟩

/-- A lower half-integer cut can only be lost at the very last floor,
and only for a single odd value of the fast multiplicity. -/
theorem Inside.lost (h : Inside F b p q) (g : Inside F b P Q)
    (hb : 0 < b) (lo : a*q < 2*(p*b)) (bad : 2*(P*b) ≤ a*Q) :
    a = 2*F b + 1 := by
  have u : a < 2*(F b+1) := by
    suffices k : a*q < 2*(F b+1)*q from Nat.lt_of_mul_lt_mul_right k
    rw [Nat.mul_assoc]
    exact lo.trans (Nat.mul_lt_mul_of_pos_left (h.2 b hb le_rfl).2 (by decide))
  have l : 2*F b < a := by
    suffices k : 2*F b*Q < a*Q from Nat.lt_of_mul_lt_mul_right k
    rw [Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left (g.2 b hb le_rfl).1 (by decide : 0 < 2)).trans_le bad
  omega

theorem Inside.even_lower (h : Inside F b p q) (g : Inside F b P Q)
    (hb : 0 < b) (lo : a*q < 2*(p*b)) (even : 2 ∣ a) : a*Q < 2*(P*b) := by
  by_contra! bad
  have := h.lost g hb lo bad
  omega

/-- At a = 7, b = 9 the denominator-minimizing mediant 5/13 loses
the analytic bound satisfied by 39/100, even though both profiles agree. -/
theorem odd_shortening :
    100 < 39*3 ∧ 39*2 < 100 ∧ 7*100 < 2*(39*9) ∧ 39*9 < (7-1)*100 ∧
    13 < 5*3 ∧ 5*2 < 13 ∧ 2*(5*9) < 7*13 ∧ 5*9 < (7-1)*13 ∧
    Inside (fun j => 39*j/100) 9 5 13 ∧
    (∀ c d, Inside (fun j => 39*j/100) 9 c d → 13 ≤ d) ∧
    (∀ i, order 100 39 7 9 i = order 13 5 7 9 i) ∧
    (∀ j, order 39 100 9 7 j = order 5 13 9 7 j) := by
  have h := original (p:=39) (q:=100) (b:=9) (by decide) (by decide)
  have g : Inside (fun j => 39*j/100) 9 5 13 :=
    h.ends (l:=8) (r:=5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    g,fun c d t => ?_,h.profiles g 7⟩
  exact denom (l:=8) (r:=5) (A:=3) (B:=2) (by decide)
    (t.2 8 (by decide) (by decide)).1 (t.2 5 (by decide) (by decide)).2
end

end
end EPI.Incidence.Coble.ShortContact
