import EPIPaperICommonCompletionJetTransfer

/-! I, §7.1. The common-value equalizer has the two required branches. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {I : Ideal A} {J : Ideal B} {L : Ideal C}

section
/-! I, §7.1. Powers of the common vanishing ideal. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {u v : B →+* PowerSeries K} {l : A →+* B}
    {M : Ideal B}

theorem common_powers (hl : Function.Injective l)
    (e : ∀ a, a ∈ I ↔ l a ∈ M) (p : ∀ b ∈ M, ∃ a, l a = b)
    (n : ℕ) (a : A) : a ∈ I^n ↔ l a ∈ M^n := by
  have h : I.map l ≤ M := Ideal.map_le_iff_le_comap.mpr (fun x => (e x).mp)
  refine ⟨fun ha => ?_,fun ha => ?_⟩
  · have t := Ideal.mem_map_of_mem l ha
    rw [Ideal.map_pow] at t
    exact (pow_le_pow_left h _) t
  suffices ∀ m : ℕ, ∀ b ∈ M^(m+1), ∃ x ∈ I^(m+1), l x = b by
    cases n with
    | zero => simp
    | succ i =>
      obtain ⟨x,hx,he⟩ := this i _ ha
      rwa [← hl he]
  intro m
  induction m with
  | zero =>
    simp only [zero_add,pow_one]
    intro b hb
    obtain ⟨x,rfl⟩ := p b hb
    exact ⟨x,(e x).mpr hb,rfl⟩
  | succ i ih =>
    intro b hb
    rw [pow_succ] at hb ⊢
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro y hy z hz
      obtain ⟨s,hs,rfl⟩ := ih _ hy
      obtain ⟨t,rfl⟩ := p z hz
      exact ⟨s*t,Ideal.mul_mem_mul hs ((e t).mpr hz),map_mul l s t⟩
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact ⟨s+t,add_mem hs ht,map_add l s t⟩
end

section
/-! I, §7.1. Simultaneous interpolation at two smooth points. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {u v : B →+* PowerSeries K} {l : A →+* B}
    {M : Ideal B}

theorem OneJet.zero (h : OneJet J u) (b : B) :
    b ∈ J ↔ constantCoeff (u b) = 0 := by
  simpa only [pow_one,X_dvd_iff] using h.order 1 b

theorem join_jets (h : OneJet J u) (k : OneJet M v) (p : IsCoprime J M)
    (n : ℕ) (x y : PowerSeries K) :
    ∃ b, modX K n (u b) = modX K n x ∧ modX K n (v b) = modX K n y := by
  obtain ⟨a,ha⟩ := h.onto n x
  obtain ⟨b,hb⟩ := k.onto n y
  obtain ⟨q,hq⟩ := (Ideal.quotientInfEquivQuotientProd (J^n) (M^n) p.pow).surjective
    (Ideal.Quotient.mk _ a,Ideal.Quotient.mk _ b)
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨t,(h.continuous.same (congrArg Prod.fst hq)).trans ha,
    (k.continuous.same (congrArg Prod.snd hq)).trans hb⟩
end

section
/-! I, §7.1. The common-value equalizer has the two required branches. -/
open PowerSeries
variable {f g : A →+* PowerSeries K} {u v : B →+* PowerSeries K} {l : A →+* B}
    {M : Ideal B}

theorem of_equal_values (h : OneJet J u) (k : OneJet M v) (p : IsCoprime J M)
    (hl : Function.Injective l) (e : ∀ a, a ∈ I ↔ l a ∈ J)
    (z : ∀ b, (∃ a, l a = b) ↔ constantCoeff (u b) = constantCoeff (v b)) :
    TwoJets I (u.comp l) (v.comp l) := by
  have c (a : A) := (z _).mp ⟨a,rfl⟩
  have m (a : A) : a ∈ I ↔ l a ∈ J ⊓ M := by
    rw [Ideal.mem_inf,e,h.zero,k.zero,← c,and_self]
  have s (b : B) (hb : b ∈ J ⊓ M) : ∃ a, l a = b :=
    (z b).mpr (((h.zero _).mp hb.1).trans ((k.zero _).mp hb.2).symm)
  refine ⟨c,fun n a => ?_,fun n x y xy => ?_⟩
  · rw [common_powers hl m s,← Ideal.mul_eq_inf_of_isCoprime p,mul_pow,Ideal.mul_eq_inf_of_isCoprime p.pow,Ideal.mem_inf,h.order,k.order]
    rfl
  obtain ⟨b,hb,kb⟩ := join_jets h k p (n+1) x y
  have t := (const_eq (Nat.succ_pos n) hb).trans
    (xy.trans (const_eq (Nat.succ_pos n) kb).symm)
  obtain ⟨a,rfl⟩ := (z b).mpr t
  exact ⟨a,drop (Nat.le_succ n) hb,drop (Nat.le_succ n) kb⟩
end

end
end EPI.FastChain.Completion
