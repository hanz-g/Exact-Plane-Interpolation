import EPIPaperICommonCompletionComparison

/-! I, §7.1. Jets before and after localization. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {I : Ideal A} {J : Ideal B} {L : Ideal C}

section
/-! I, §7.1. A polynomial jet criterion is equivalent before and after a change preserving the jet quotients. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {u v : B →+* PowerSeries K} {l : A →+* B}

theorem divisible_iff {n : ℕ} {x y : PowerSeries K} (e : modX K n x = modX K n y) :
    X^n ∣ x ↔ X^n ∣ y := by
  simpa only [equal_iff,sub_zero] using
    (show (modX K n x = modX K n 0) ↔ (modX K n y = modX K n 0) by rw [e])

structure OneJet (I : Ideal A) (f : A →+* PowerSeries K) : Prop where
  order : ∀ n a, a ∈ I^n ↔ X^n ∣ f a
  onto : ∀ n (x : PowerSeries K), ∃ a, modX K n (f a) = modX K n x

theorem OneJet.continuous (d : OneJet I f) : ContinuousAtIdeal I f :=
  fun n a => (d.order n a).mp

theorem OneJet.forward (d : OneJet I f) (h : OnJets I J l)
    (e : ∀ a, u (l a) = f a) : OneJet J u := by
  have c := h.continuous d.continuous e
  constructor
  · intro n b
    obtain ⟨a,k⟩ := h.onto n b
    have z := c.same k
    rw [← Ideal.Quotient.eq_zero_iff_mem,← k,
      Ideal.Quotient.eq_zero_iff_mem,h.order,d.order]
    rw [e] at z
    exact divisible_iff z
  intro n x
  obtain ⟨a,ha⟩ := d.onto n x
  exact ⟨l a,by rw [e,ha]⟩

theorem OneJet.back (d : OneJet J u) (h : OnJets I J l)
    (e : ∀ a, u (l a) = f a) : OneJet I f := by
  constructor
  · intro n a
    rw [← h.order,d.order,e]
  intro n x
  obtain ⟨b,hb⟩ := d.onto n x
  obtain ⟨a,ha⟩ := h.onto n b
  exact ⟨a,by rw [← e,d.continuous.same ha,hb]⟩
end

section
/-! I, §7.1. A simultaneous jet computation on an affine neighborhood passes to the local ring. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {u v : B →+* PowerSeries K} {l : A →+* B}

theorem TwoJets.forward (d : TwoJets I f g) (h : OnJets I J l)
    (e : ∀ a, u (l a) = f a) (t : ∀ a, v (l a) = g a) : TwoJets J u v := by
  have m := h.continuous d.fst e
  have w := h.continuous d.snd t
  constructor
  · intro b
    obtain ⟨a,k⟩ := h.onto 1 b
    rw [← const_eq zero_lt_one (m.same k),← const_eq zero_lt_one (w.same k),e,t,d.value]
  · intro n b
    obtain ⟨a,k⟩ := h.onto n b
    rw [← Ideal.Quotient.eq_zero_iff_mem,← k,Ideal.Quotient.eq_zero_iff_mem,h.order,
      d.order,← divisible_iff (m.same k),← divisible_iff (w.same k),e,t]
  intro n x y k
  obtain ⟨a,l₁,l₂⟩ := d.onto n x y k
  exact ⟨l a,by rw [e,l₁],by rw [t,l₂]⟩
end

end
end EPI.FastChain.Completion
