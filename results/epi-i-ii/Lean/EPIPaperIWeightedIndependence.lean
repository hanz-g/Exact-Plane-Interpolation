import Mathlib.Algebra.BigOperators.Fin
import EPIPaperIWeightedPeeling

/-! Uniqueness of all coefficients of an arbitrary positive
weighted layer. Proof by reduction modulo t and cancellation,
without completion or a choice of a transverse coordinate. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}

def layer (x t : A) (q : ℕ) {m : ℕ} (a : Fin (m+1) → A) :=
  ∑ i, a i * (x^i.val*t^(q*(m-i.val)))

theorem layer_zero (x t : A) (q : ℕ) (a : Fin 1 → A) :
    layer x t q (m:=0) a = a 0 := by simp [layer]

theorem layer_step (x t : A) (q : ℕ) (a : Fin (m+2) → A) :
    layer x t q a = t^q * layer x t q (fun i => a (Fin.castSucc i)) +
      a (Fin.last (m+1))*x^(m+1) := by
  unfold layer
  rw [Fin.sum_univ_castSucc,Fin.val_last,Nat.sub_self,mul_zero,pow_zero,mul_one,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have lt := i.isLt
  rw [Fin.val_castSucc,show m+1-i.val=m-i.val+1 by omega,Nat.mul_succ,pow_add]
  ring

variable [IsDomain A] [IsDomain B]

theorem Parameter.layer_unique (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (a : Fin (m+1) → A) (h : layer x t q a ∈ initialWeightIdeal x t q (q*m+1)) :
    ∀ i, a i ∈ Ideal.span ({x,t} : Set A) := by
  induction m with
  | zero =>
    rw [layer_zero] at h
    have l := P.special_dvd hq h
    rw [ceil_successor hq,pow_one] at l
    intro i
    rw [show i = 0 by omega]
    exact P.coeff_mem.mpr l
  | succ m ih =>
    rw [layer_step] at h
    have e := P.peel hx hq h
    have h₁ := initial_monomial_coefficient_mod_curve (x:=x) (t:=t)
      (a:=a (Fin.last (m+1))) (b:=0) q (m+1) 0 hq (by rwa [sub_zero])
    rw [pow_zero,mul_one,zero_mul,sub_zero,Nat.add_zero] at h₁
    have h₂ := Ideal.sub_mem _ h h₁
    rw [add_sub_cancel_right,Nat.mul_succ,show q*m+q+1=q*m+1+q by omega] at h₂
    exact Fin.lastCases e (ih _ (P.colon_pow hx hq h₂))

omit [IsDomain A] [IsDomain B] in
theorem layer_remainder (x t : A) (w q : ℕ) (a : Fin (w/q+1) → A) :
    (∑ i, a i * (x^i.val*t^(w-q*i.val))) = t^(w%q) * layer x t q a := by
  rw [layer,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val ≤ w/q := Nat.le_of_lt_succ i.isLt
  have eq : w-q*i.val = w%q + q*(w/q-i.val) := by
    rw [Nat.mul_sub]
    have d := Nat.mod_add_div w q
    have e := Nat.mul_le_mul_left q h
    omega
  rw [eq,pow_add]
  ring

theorem Parameter.all_coefficients (P : Parameter ρ t) (hx : ρ x ≠ 0) (hq : 0 < q)
    (a : Fin (w/q+1) → A)
    (h : (∑ i, a i * (x^i.val*t^(w-q*i.val))) ∈ initialWeightIdeal x t q (w+1)) :
    ∀ i, a i ∈ Ideal.span ({x,t} : Set A) := by
  rw [layer_remainder,show w+1=q*(w/q)+1+w%q by have := Nat.mod_add_div w q;omega] at h
  exact P.layer_unique hx hq a (P.colon_pow hx hq h)

end
end EPI.Incidence.Coble.TwoWeights
