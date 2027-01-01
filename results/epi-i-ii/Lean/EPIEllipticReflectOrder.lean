import EPIPaperICommonDegreeCutoff

/-! A pointed power series with a parameter in its image reflects all powers of a rational principal ideal. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false

open Finset Module LinearMap
variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    {x : A} {I : Ideal A}
open PowerSeries


variable {f : A →ₐ[K] PowerSeries K}

theorem SimpleIdeal.reflect_zero (h : SimpleIdeal K I)
    (v : ∀ y ∈ I, X ∣ f y) (d : X ∣ f x) : x ∈ I := by
  obtain ⟨p,t,e,_⟩ := h
  have b : x - algebraMap K A (p x) ∈ I := by
    rw [e,RingHom.mem_ker]
    change p (x - algebraMap K A (p x)) = 0
    rw [map_sub,p.commutes,Algebra.algebraMap_self_apply,sub_self]
  have w := v _ b
  rw [map_sub,f.commutes] at w
  have u := dvd_sub d w
  rw [sub_sub_cancel, X_dvd_iff] at u
  have a : p x = 0 := by simpa using u
  exact e.symm ▸ (show x ∈ RingHom.ker p.toRingHom from a)

theorem SimpleIdeal.reflect (h : SimpleIdeal K I)
    (v : ∀ y ∈ I, X ∣ f y) {u : A} (k : f u = X)
    {n : ℕ} (d : X^n ∣ f x) : x ∈ I^n := by
  have j := h.reflect_zero v (dvd_of_eq k.symm)
  obtain ⟨p,t,e,l⟩ := h
  have m : f t ∣ X := k ▸ map_dvd f (Ideal.mem_span_singleton.mp (l ▸ j : u ∈ Ideal.span {t}))
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have r := SimpleIdeal.reflect_zero (I:=I) ⟨p,t,e,l⟩ v
      ((dvd_pow_self X (Nat.succ_ne_zero n)).trans d)
    rw [l,Ideal.mem_span_singleton] at r
    obtain ⟨y,rfl⟩ := r
    rw [map_mul,pow_succ'] at d
    have w : X^n ∣ f y := by
      obtain ⟨a,l⟩ := d.trans (mul_dvd_mul_right m (f y))
      exact ⟨a,mul_left_cancel₀ X_ne_zero (l.trans (mul_assoc _ _ _))⟩
    rw [pow_succ']
    exact Ideal.mul_mem_mul (l.symm ▸ Ideal.mem_span_singleton_self t) (ih w)

end
end EPI.Elliptic
