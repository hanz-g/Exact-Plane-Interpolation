import EPIPaperICobleSecondNativeEulerShearedRowRatios

/-! Arbitrary genuine normalized native Euler rows: a pair of coefficient
lifts gives a nonzero actual Rees index whenever the coefficient row in
the same reduced centre quotient is nonzero. Both cancellations are
those of the original ordered regular pair. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII
set_option autoImplicit false
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)
private abbrev Q := Ideal.Quotient.mk I
private abbrev J (t : actualReesIndex I) := Ideal.span (Set.singleton t.val)

theorem native_linear_row_nonzero_of_regular (a b : A)
    (ht : ∀ z : A, s.val*z ∈ Ideal.span (Set.singleton t.val) → z ∈ Ideal.span (Set.singleton t.val))
    (hs : ∀ z : A, t.val*z ∈ Ideal.span (Set.singleton s.val) → z ∈ Ideal.span (Set.singleton s.val))
    (hn : Q I a ≠ 0 ∨ Q I b ≠ 0) :
    a*s.val+b*t.val ≠ 0 := by
  intro h
  let Lt : Ideal A := Ideal.span (Set.singleton t.val)
  let Ls : Ideal A := Ideal.span (Set.singleton s.val)
  have htI : Lt≤I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr t.property.1)
  have hsI : Ls≤I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr s.property.1)
  have hsa : s.val*a = -(b*t.val) := by
    calc
      _ = (a*s.val+b*t.val)-b*t.val := by ring
      _ = _ := by rw [h,zero_sub]
  have htb : t.val*b = -(a*s.val) := by
    calc
      _ = (a*s.val+b*t.val)-a*s.val := by ring
      _ = _ := by rw [h,zero_sub]
  have ha : Q I a=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (htI (ht a
    ((congrArg (fun z => z∈Lt) hsa).mpr (Lt.neg_mem (Lt.mul_mem_left b (Ideal.subset_span (Set.mem_singleton _)))))))
  have hb : Q I b=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hsI (hs b
    ((congrArg (fun z => z∈Ls) htb).mpr (Ls.neg_mem (Ls.mul_mem_left a (Ideal.subset_span (Set.mem_singleton _)))))))
  exact hn.elim (fun h' => h' ha) (fun h' => h' hb)

def actualNativeLinearRow (a b : A) (hn : a*s.val+b*t.val ≠ 0) : actualReesIndex I :=
  ⟨a*s.val+b*t.val,I.add_mem (I.mul_mem_left a s.property.1) (I.mul_mem_left b t.property.1),hn⟩

theorem exists_actual_native_linear_row_of_quotient_coefficients
    (a b : A ⧸ I)
    (ht : ∀ z : A, s.val*z ∈ Ideal.span (Set.singleton t.val) → z ∈ Ideal.span (Set.singleton t.val))
    (hs : ∀ z : A, t.val*z ∈ Ideal.span (Set.singleton s.val) → z ∈ Ideal.span (Set.singleton s.val))
    (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (a' b' : A) (r : actualReesIndex I),
      Q I a'=a ∧ Q I b'=b ∧ r.val=a'*s.val+b'*t.val := by
  obtain ⟨a',ha⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b',hb⟩ := Ideal.Quotient.mk_surjective b
  have hnon : Q I a' ≠ 0 ∨ Q I b' ≠ 0 := by rw [ha,hb]; exact hn
  let r := actualNativeLinearRow I t s a' b' (native_linear_row_nonzero_of_regular I t s a' b' ht hs hnon)
  exact ⟨a',b',r,ha,hb,rfl⟩

end EPIPaperI.CobleSecondBlowupChart
