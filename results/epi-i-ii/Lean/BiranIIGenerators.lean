import BiranIIDescent

/-! It suffices to check chart regularity for a finite set of
generators. This version permits simultaneous clearing of local
denominators on a distinguished neighbourhood. -/
namespace BiranII
noncomputable section
variable {A L : Type*} [CommRing A] [IsDomain A] [Field L]
  [Algebra A L] [IsFractionRing A L] (I : Ideal A) (z : L)

def onGenerators (S : Finset A) : Prop := ∀ f ∈ S, f ≠ 0 → z ∈ reesChart I f L

omit [IsDomain A] in
theorem stable_generators (S : Finset A) (h : onGenerators I z S) (hs : Ideal.span (S : Set A) ≤ I) :
    ∃ n, carries I z ((Ideal.span (S : Set A))^n) n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,?_⟩
    intro a ha
    simp only [Finset.coe_empty,Ideal.span_empty,pow_one,Submodule.mem_bot] at ha
    subst a
    exact ⟨0,zero_mem _,by rw [map_zero,mul_zero]⟩
  | @insert a S _ ih =>
    rw [Finset.coe_insert,Ideal.span_insert] at hs ⊢
    obtain ⟨ha,hs⟩ := sup_le_iff.mp hs
    obtain ⟨n,hn⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf)) hs
    by_cases h0 : a = 0
    · subst a
      simpa using (show ∃ n, carries I z ((Ideal.span (S : Set A))^n) n from ⟨n,hn⟩)
    have hf : a ∈ I := ha (Ideal.subset_span (Set.mem_singleton a))
    obtain ⟨r,b,hb,e⟩ := chart_fraction I a hf h0 (h a (Finset.mem_insert_self _ _) h0)
    exact ⟨r+n,carries_sup I z ha hs (carries_one I z r hb e) hn⟩

variable [IsNoetherianRing A]

theorem integral_generators (hi : I ≠ ⊥) (S : Finset A)
    (hs : Ideal.span (S : Set A) = I) (h : onGenerators I z S) : IsIntegral A z := by
  obtain ⟨n,hn⟩ := stable_generators I z S h hs.le
  rw [hs] at hn
  let l := Algebra.linearMap A L
  have hl : Function.Injective l := IsFractionRing.injective A L
  let N := Submodule.map l (I^n)
  have hN : N ≠ ⊥ := by
    obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    intro he
    have hm : l (f^n) ∈ N := ⟨_,Ideal.pow_mem_pow hf n,rfl⟩
    rw [he,Submodule.mem_bot] at hm
    exact pow_ne_zero n hf' (hl (hm.trans (map_zero l).symm))
  have hf : N.FG := (IsNoetherian.noetherian (I^n)).map l
  refine isIntegral_of_smul_mem_submodule N hN hf z ?_
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hz⟩ := hn a ha
  exact ⟨b,hb,hz.symm⟩

end
end BiranII
