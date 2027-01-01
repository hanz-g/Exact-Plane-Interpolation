import EPI.FiberCancellation

/-! A certified order bound with its (possibly zero) boundary
coefficient. The outer variable is w, with arbitrary coefficient ring. -/
namespace EPI.Roster.Transform
open Polynomial
noncomputable section
set_option autoImplicit false
variable {R : Type*} [CommRing R] {m n : ℕ} {p q : R[X]} {a b : R}

structure Initial (n : ℕ) (a : R) (p : R[X]) : Prop where
  dvd : X^n ∣ p
  coeff : p.coeff n = a

namespace Initial

theorem zero (p : R[X]) : Initial 0 (p.eval 0) p :=
  ⟨by rw [pow_zero]; exact one_dvd _,coeff_zero_eq_eval_zero _⟩

theorem at_zero (h : p.eval 0 = a) : Initial 0 a p := h ▸ zero p

theorem boundary : Initial n (1 : R) (X^n) := ⟨dvd_refl _,by simp⟩

theorem null (n : ℕ) : Initial n (0 : R) 0 := ⟨dvd_zero _,by simp⟩

theorem quotient (h : Initial n a p) : ∃ f : R[X], p = X^n * f ∧ f.eval 0 = a := by
  obtain ⟨f,hf⟩ := h.dvd
  refine ⟨f,hf,?_⟩
  have e := h.coeff
  rw [hf,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at e
  exact e

theorem of_quotient {f : R[X]} (e : p = X^n*f) (h : f.eval 0 = a) : Initial n a p := by
  refine ⟨⟨f,e⟩,?_⟩
  rw [e,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,h]

theorem add (h : Initial n a p) (g : Initial n b q) : Initial n (a+b) (p+q) :=
  ⟨dvd_add h.dvd g.dvd,by rw [coeff_add,h.coeff,g.coeff]⟩

theorem sub (h : Initial n a p) (g : Initial n b q) : Initial n (a-b) (p-q) :=
  ⟨dvd_sub h.dvd g.dvd,by rw [coeff_sub,h.coeff,g.coeff]⟩

theorem mul (h : Initial n a p) (g : Initial m b q) : Initial (n+m) (a*b) (p*q) := by
  obtain ⟨f,hf,ef⟩ := h.quotient
  obtain ⟨s,hs,es⟩ := g.quotient
  apply of_quotient (f := f*s)
  · rw [hf,hs,pow_add]
    ring
  rw [eval_mul,ef,es]

theorem pow (h : Initial n a p) (d : ℕ) : Initial (n*d) (a^d) (p^d) := by
  obtain ⟨f,hf,ef⟩ := h.quotient
  apply of_quotient (f := f^d)
  · rw [hf,mul_pow,pow_mul]
  rw [eval_pow,ef]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]} {c : ι → R}
    (h : ∀ i ∈ s, Initial n (c i) (f i)) :
    Initial n (∑ i ∈ s, c i) (∑ i ∈ s, f i) :=
  ⟨Finset.dvd_sum fun i hi => (h i hi).dvd,by
    rw [finsetSum_coeff]
    exact Finset.sum_congr rfl (fun i hi => (h i hi).coeff)⟩

theorem unique (h : Initial n a p) (g : Initial n b p) : a = b :=
  h.coeff.symm.trans g.coeff

theorem drop {k : ℕ} (h : Initial n a p) (hk : k < n) : Initial k 0 p :=
  ⟨dvd_trans (pow_dvd_pow _ hk.le) h.dvd,(X_pow_dvd_iff.mp h.dvd) k hk⟩

variable [IsDomain R]

theorem cancel_order (h : Initial n a p) (ha : a ≠ 0) (g : X^(n+m) ∣ p*q) : X^m ∣ q := by
  obtain ⟨f,hf,ef⟩ := h.quotient
  rw [hf,pow_add,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at g
  have z : ¬X ∣ f := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,ef]
    exact ha
  exact prime_X.pow_dvd_of_dvd_mul_left _ z g

theorem cancel (h : Initial n a p) (ha : a ≠ 0) (g : Initial (n+m) (a*b) (p*q)) :
    Initial m b q := by
  have d := h.cancel_order ha g.dvd
  have e : Initial m (q.coeff m) q := ⟨d,rfl⟩
  exact ⟨d,mul_left_cancel₀ ha ((h.mul e).unique g)⟩

end Initial
end
end EPI.Roster.Transform
