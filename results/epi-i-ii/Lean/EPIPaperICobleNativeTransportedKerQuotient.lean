import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Quotient readback through a specified ring equivalence. Kept small
so the native first-family localization type is never unfolded in
constructing the quotient equivalence. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
universe u

theorem native_transported_kernel_quotient_equiv
    {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    (E : A ≃+* B) (q : A →+* D) (hq : Function.Surjective q)
    (I : Ideal B) (hI : I = q.ker.map E.toRingHom) :
    ∃ e : (B ⧸ I) ≃+* D, ∀ a : A, e (Ideal.Quotient.mk I (E a))=q a := by
  have hKer : I.comap E.toRingHom = q.ker :=
    (congrArg (Ideal.comap E.toRingHom) hI).trans
      (Ideal.comap_map_of_bijective E.toRingHom E.bijective)
  have hEq (b : B) : b∈I ↔ q (E.symm b)=0 := by
    have h : b∈I ↔ E.symm b∈I.comap E.toRingHom := by
      change b∈I ↔ E (E.symm b)∈I
      rw [E.apply_symm_apply]
    exact h.trans ((Iff.of_eq (congrArg (fun J : Ideal A => E.symm b∈J) hKer)).trans RingHom.mem_ker)
  let f : B ⧸ I →+* D := Ideal.Quotient.lift I (q.comp E.symm.toRingHom)
    (fun b hb => (hEq b).mp hb)
  have hf (b : B) : f (Ideal.Quotient.mk I b) = q (E.symm b) := rfl
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hEq b).mpr ((hf b).symm.trans hx))
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨a,ha⟩ := hq z
    exact ⟨Ideal.Quotient.mk I (E a),(hf (E a)).trans ((congrArg q (E.symm_apply_apply a)).trans ha)⟩
  exact ⟨RingEquiv.ofBijective f ⟨hi,hs⟩,fun a => (hf (E a)).trans (congrArg q (E.symm_apply_apply a))⟩

end EPIPaperI.CobleSecondBlowupChart
