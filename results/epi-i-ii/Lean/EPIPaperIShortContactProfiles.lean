import EPIPaperIShortContactFraction

/-! Both crossing profiles are determined by b strict cuts, including
the clipped inverse-speed profile. The shorter speed need only be used
in Lemma 3.1. -/
namespace EPI.Incidence.Coble.ShortContact
noncomputable section
set_option autoImplicit false
variable {F : ℕ → ℕ} {a b p q P Q : ℕ}

open EPI.Incidence.Coble.TwoWeights

theorem Inside.compare (h : Inside F b p q) {i j : ℕ} (pos : 0 < j) (le : j ≤ b) :
    j ≤ q*i/p ↔ F j < i := by
  have hp := h.num (pos.trans_le le)
  rw [Nat.le_div_iff_mul_le hp,Nat.mul_comm j p, Nat.mul_comm q i]
  have c := h.2 j pos le
  constructor
  · intro e
    exact Nat.lt_of_mul_lt_mul_right (c.1.trans_le e)
  intro hi
  exact c.2.le.trans (Nat.mul_le_mul_right _ hi)

theorem Inside.clipped (h : Inside F b p q) (g : Inside F b P Q) (i : ℕ) :
    b - q*i/p = b - Q*i/P := by
  have e (j) (pos : 0 < j) (le : j ≤ b) : j ≤ q*i/p ↔ j ≤ Q*i/P :=
    (h.compare pos le).trans (g.compare pos le).symm
  rcases lt_trichotomy (q*i/p) (Q*i/P) with l|l|l
  · by_cases u : q*i/p+1 ≤ b
    · have := (e _ (Nat.zero_lt_succ _) u).mpr l
      omega
    · omega
  · rw [l]
  · by_cases u : Q*i/P+1 ≤ b
    · have := (e _ (Nat.zero_lt_succ _) u).mp l
      omega
    · omega

theorem Inside.profiles (h : Inside F b p q) (g : Inside F b P Q) (a : ℕ) :
    (∀ i, order q p a b i = order Q P a b i) ∧
    (∀ j, order p q b a j = order P Q b a j) := by
  refine ⟨fun i => h.clipped g (a-i),?_⟩
  intro j
  unfold order
  rcases Nat.eq_zero_or_pos (b-j) with z|z
  · simp [z]
  · rw [h.div z (Nat.sub_le _ _),g.div z (Nat.sub_le _ _)]

theorem Inside.upper (h : Inside F b p q) (g : Inside F b P Q) (hb : 0 < b)
    (top : p*b < a*q) : P*b < a*Q := by
  have l : F b < a := Nat.lt_of_mul_lt_mul_right ((h.2 b hb le_rfl).1.trans top)
  exact (g.2 b hb le_rfl).2.trans_le (Nat.mul_le_mul_right _ l)

theorem shortened (cop : p.Coprime q) (big : b < q) (hb : 0 < b) (top : p*b < a*q) :
    ∃ P Q : ℕ, 0 < P ∧ P.Coprime Q ∧ b < Q ∧ Q ≤ 2*b ∧
      (∀ c d, Inside (fun j => p*j/q) b c d → Q ≤ d) ∧
      P*b < a*Q ∧ max (Q*a) (P*b) ≤ 2*b*a ∧
      (∀ i, order q p a b i = order Q P a b i) ∧
      (∀ j, order p q b a j = order P Q b a j) := by
  have h := original cop big
  obtain ⟨P,Q,hp,g,l,u,f,least⟩ := short h hb
  have r := h.upper f hb top
  refine ⟨P,Q,hp,g,l,u,least,r,?_,h.profiles f a⟩
  rw [max_eq_left (by rw [Nat.mul_comm Q a];exact r.le : P*b ≤ Q*a)]
  exact Nat.mul_le_mul_right a u

theorem example_2107 :
    (∀ c d, Inside (fun j => 5871232*j/15019875) 195 c d → 197 ≤ d) ∧
    (∀ i, order 15019875 5871232 80 195 i = order 197 77 80 195 i) ∧
    (∀ j, order 5871232 15019875 195 80 j = order 77 197 195 80 j) ∧
    max (197*80) (77*195) = 15760 ∧ max (15019875*80) (5871232*195) = 1201590000 := by
  have h := original (p:=5871232) (q:=15019875) (b:=195) (by decide) (by decide)
  have h' : Inside (fun j => 5871232*j/15019875) 195 77 197 := by
    exact h.ends (l:=87) (r:=110) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨f,s⟩ := h.profiles h' 80
  refine ⟨fun c d g => ?_,f,s,by decide,by decide⟩
  exact denom (A:=34) (B:=43) (l:=87) (r:=110) (j:=d) (C:=c)
    (by decide) (g.2 87 (by decide) (by decide)).1 (g.2 110 (by decide) (by decide)).2

end
end EPI.Incidence.Coble.ShortContact
