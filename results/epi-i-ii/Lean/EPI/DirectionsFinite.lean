import EPI.DirectionsDivisor

/-! A finite test in the original source, using only central orders
and divisibility by three lines with clipped exponents. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [DecidableEq I] (A B : Finset (Odd q))

namespace Orders
variable (o : Cluster K) (w : Orders)

def cutoff := w.l + max w.p (max w.q w.r)

omit [DecidableEq I] in
theorem automatic {j : ℕ} (hj : w.cutoff ≤ j) (y : Layer K j) :
    form K j y ∈ w.rowSpace o j := by
  have a : (form K j y).IsHomogeneous j := ((coordinates K j).symm y).property
  simp only [cutoff] at hj
  rw [row_iff o w a,ite_eq_right (by omega)]
  simp only [divisor,show w.p-(j-w.l) = 0 by omega,show w.q-(j-w.l) = 0 by omega,
    show w.r-(j-w.l) = 0 by omega,pow_zero,one_mul,one_dvd]

def holds (y : Jets K) :=
  (∀ j < w.l, y j = 0) ∧ ∀ j, w.l ≤ j → j < w.cutoff →
    w.divisor o (j-w.l) ∣ form K j (y j)

omit [DecidableEq I] in
theorem holds_iff (y : Jets K) :
    w.holds o y ↔ ∀ j, form K j (y j) ∈ w.rowSpace o j := by
  have a (j : ℕ) : (form K j (y j)).IsHomogeneous j := ((coordinates K j).symm (y j)).property
  constructor
  · rintro ⟨z,e⟩ j
    by_cases t : j < w.l
    · rw [z j t,map_zero]
      exact zero_mem _
    by_cases b : j < w.cutoff
    · rw [w.row_iff o (a j),ite_eq_right t]
      exact e j (le_of_not_gt t) b
    exact automatic o w (le_of_not_gt b) _
  intro h
  simp only [row_iff o w (a _)] at h
  constructor
  · intro j t
    have l := h j
    rw [ite_eq_left t] at l
    exact form_injective K j (l.trans (map_zero _).symm)
  intro j t _
  simpa only [ite_eq_right (not_lt.mpr t)] using h j

end Orders

omit [DecidableEq I] in
theorem finite_iff (p : I → Orders) (x : V) :
    x ∈ prescribed C q F p ↔
      C x = 0 ∧ ∀ i, (p i).holds (q i) (fun j => F i j x) := by
  simp only [prescribed_iff,Orders.holds_iff]

variable [Fintype I]

theorem maximum_prescribed (h : Disjoint A B) :
    maximum C q F A B = Finset.univ.sup fun J : Finset (Even q) =>
      finrank K (prescribed C q F (orderAt q A B J)) - ∑ i ∈ Finset.univ \ J, price q i := by
  unfold maximum
  apply Finset.sup_congr rfl
  intro J _
  rw [prescribed_eq C q F A B J h]

end Cluster

end
end EPI.Quartet
