import EPI.IncidenceDigit

/-! Fixed-inverse iteration. One application gains at least one digit, independently of prior precision. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {ι R S : Type*} [CommRing R] [CommRing S] [Fintype ι]
  {p : R} {f : R →+* S} {x : ι → R} {s : ι → S} {n : ℕ}
  {F : Equations ι} {B : Matrix ι ι R}

def step (F : Equations ι) (B : Matrix ι ι R) (x : ι → R) :=
  x - B *ᵥ value F x

theorem step_diff (h : Van (p^n) (value F x)) (B : Matrix ι ι R) :
    Van (p^n) (step F B x - x) := by
  rw [step,sub_sub_cancel_left]
  exact (h.matrix B).neg

variable [DecidableEq ι]

theorem step_value (F : Equations ι) (B : Matrix ι ι R) (x : ι → R) :
    value F (step F B x) = (1 - slope F (step F B x) x * B) *ᵥ value F x := by
  have a := slope_mul F (step F B x) x
  have e : step F B x - x = -(B *ᵥ value F x) := sub_sub_cancel_left _ _
  rw [e,mulVec_neg] at a
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_add_neg,a,add_sub_cancel]

namespace Chart

theorem improves (h : Chart p f F s B) (a : f ∘ x = s)
    (v : Van (p^n) (value F x)) (b : 1 ≤ n) :
    f ∘ step F B x = s ∧ Van (p^(n+1)) (value F (step F B x)) := by
  have r := (h.mod.same ((step_diff v B).weaken (dvd_pow_self p (by omega)))).trans a
  refine ⟨r,?_⟩
  rw [step_value,pow_succ']
  exact v.improve h.mod (h.error r a)

end Chart

def digits (F : Equations ι) (B : Matrix ι ι R) (x : ι → R) (r : ℕ) : ℕ → ι → R
  | 0 => x
  | n+1 => if n < r then x else step F B (digits F B x r n)

omit [DecidableEq ι] in
theorem digits_first {r : ℕ} (b : n ≤ r) : digits F B x r n = x := by
  cases n with
  | zero => rfl
  | succ n => rw [digits,ite_eq_left (by omega)]

theorem Chart.precision (h : Chart p f F s B) (a : f ∘ x = s) {r : ℕ} (l : 1 ≤ r)
    (v : Van (p^r) (value F x)) (n : ℕ) :
    f ∘ digits F B x r n = s ∧ Van (p^n) (value F (digits F B x r n)) := by
  induction n with
  | zero => exact ⟨a,v.weaken (pow_dvd_pow _ (Nat.zero_le _))⟩
  | succ n k =>
    by_cases b : n < r
    · rw [digits_first b]
      exact ⟨a,v.weaken (pow_dvd_pow _ b)⟩
    rw [digits,ite_eq_right b]
    exact h.improves k.1 k.2 (by omega)

theorem Chart.coherent (h : Chart p f F s B) (a : f ∘ x = s) {r : ℕ} (l : 1 ≤ r)
    (v : Van (p^r) (value F x)) (n : ℕ) :
    Van (p^n) (digits F B x r (n+1) - digits F B x r n) := by
  by_cases b : n < r
  · rw [digits_first b,digits_first b.le,sub_self]
    exact fun _ => dvd_zero _
  rw [digits,ite_eq_right b]
  exact step_diff (h.precision a l v n).2 B

end
end EPI.Incidence
