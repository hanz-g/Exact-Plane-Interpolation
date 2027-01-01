import EPIMarkedSingleChart

/-! Repeated division by a regular parameter. A single section
of reduction modulo x gives coordinates at all finite orders.
The coefficient space can have dimension zero. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
universe u v w
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {V : Type w} [AddCommGroup V] [Module k V]

namespace Radial
variable (x : A) (g : V →ₗ[k] A) {n : ℕ}

def row (n : ℕ) : (Fin n → V) →ₗ[k] A where
  toFun v := ∑ i, x^i.val * g (v i)
  map_add' a b := by simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,mul_smul_comm,Finset.smul_sum]

theorem step (v : Fin (n+1) → V) :
    row x g (n+1) v = g (v 0) + x * row x g n (v ∘ Fin.succ) := by
  change (∑ i, x^i.val * g (v i)) = _
  rw [Fin.sum_univ_succ]
  simp only [row,LinearMap.coe_mk,AddHom.coe_mk,Fin.val_zero,pow_zero,one_mul,
    Fin.val_succ,pow_succ',mul_assoc,Function.comp_apply,Finset.mul_sum]

theorem span (h : ∀ a, ∃ z, x ∣ a - g z) (n : ℕ) (a : A) :
    ∃ v, x^n ∣ a - row x g n v := by
  induction n generalizing a with
  | zero => exact ⟨0,by rw [pow_zero];exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨z,c,hc⟩ := h a
    obtain ⟨v,r,hr⟩ := ih c
    refine ⟨Fin.cons z v,r,?_⟩
    rw [step,Fin.cons_zero,show Fin.cons z v ∘ Fin.succ = v by funext i; simp]
    rw [← sub_sub,hc,← mul_sub,hr,pow_succ',mul_assoc]

theorem separate (hx : IsLeftRegular x) (h : ∀ z, x ∣ g z → z = 0)
    {v : Fin n → V} (t : x^n ∣ row x g n v) : v = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [step,pow_succ'] at t
    have e := h (v 0) ((dvd_add_left (dvd_mul_right x _)).mp
      (dvd_trans (dvd_mul_right x _) t))
    rw [e,map_zero,zero_add,hx.dvd_cancel_left] at t
    have u := ih t
    funext i
    exact Fin.cases e (fun j => congrFun u j) i

def expansion (hx : IsLeftRegular x) (h : ∀ a, ∃ z, x ∣ a - g z)
    (r : ∀ z, x ∣ g z → z = 0) (n : ℕ) :
    (Fin n → V) ≃ₗ[k] A ⧸ Ideal.span ({x^n} : Set A) := by
  let I := Ideal.span ({x^n} : Set A)
  let π := Ideal.Quotient.mkₐ k I
  refine LinearEquiv.ofBijective (π.toLinearMap.comp (row x g n)) ⟨?_,?_⟩
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v e
    exact separate x g hx r (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
  · intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I a
    obtain ⟨v,hv⟩ := span x g h n b
    refine ⟨v,Eq.symm ?_⟩
    change π b = π (row x g n v)
    rw [← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hv)

end Radial
end
end EPI.Incidence.Coble.TwoWeights
