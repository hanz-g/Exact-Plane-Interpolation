import EPI.CobleOrder

/-! An exact effective class is represented by a polynomial with these actual multiplicities. Division of sections subtracts the class even for signed target coefficients. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

theorem exact_exists (p : K × K) (h : f ≠ 0) : ∃ r, ExactOrder p f r := by
  classical
  have u : shift p f ≠ 0 := (map_ne_zero_iff _ (shift p).injective).mpr h
  obtain ⟨d,a⟩ := (support_nonempty.mpr u)
  have t : ∃ r : ℕ, f ∉ markedIdeal p ^ (r+1) :=
    ⟨d.degree,fun w => mem_support_iff.mp a (low w d (Nat.lt_succ_self _))⟩
  refine ⟨Nat.find t,?_,Nat.find_spec t⟩
  cases z : Nat.find t with
  | zero => simp
  | succ n => exact not_not.mp (Nat.find_min t (show n < Nat.find t by omega))

theorem ExactOrder.cancel (h : ExactOrder p f m)
    (u : f*g ∈ markedIdeal p ^ n) : g ∈ markedIdeal p ^ (n-m) := by
  by_cases a : g = 0
  · rw [a];exact Ideal.zero_mem _
  obtain ⟨r,t⟩ := exact_exists p a
  exact t.iff.mpr (by have := (h.mul t).le u;omega)

variable {v : Ten → K × K} {a b : Div}

structure Actual (v : Ten → K × K) (a : Div) (f : R K) : Prop where
  nz : f ≠ 0
  degree : (f.totalDegree : ℤ) = a.1
  positive : ∀ i, 0 ≤ a.2 i
  order : ∀ i, ExactOrder (v i) f (ordersOf a i)

theorem mem_sections : f ∈ sections v a ↔ f.totalDegree ≤ a.1.toNat ∧
    ∀ i, f ∈ markedIdeal (v i) ^ ordersOf a i := mem_system _ _ _ _

theorem Actual.effective (h : Actual v a f) : Effective v a :=
  ⟨by rw [← h.degree]; omega,f,mem_sections.mpr
    ⟨by rw [← h.degree];omega,fun i => (h.order i).1⟩,h.nz⟩

theorem Actual.divide (h : Actual v a f) (d : 0 ≤ b.1) (l : f*g ∈ sections v b) :
    g ∈ sections v (b-a) := by
  by_cases t : g = 0
  · rw [t];exact Submodule.zero_mem _
  obtain ⟨e,u⟩ := mem_sections.mp l
  rw [totalDegree_mul_of_isDomain h.nz t] at e
  rw [mem_sections]
  constructor
  · rw [Prod.fst_sub]
    have := h.degree
    omega
  intro i
  have q : ordersOf (b-a) i = ordersOf b i - ordersOf a i := by
    simp only [ordersOf,Prod.snd_sub,Pi.sub_apply]
    have := h.positive i
    omega
  rw [q]
  exact (h.order i).cancel (u i)

theorem Actual.forward (h : Actual v a f) (t : f*g ≠ 0)
    (d : 0 ≤ b.1) (l : f*g ∈ sections v b) : Effective v (b-a) := by
  have n := right_ne_zero_of_mul t
  have e := (mem_sections.mp l).1
  rw [totalDegree_mul_of_isDomain h.nz n] at e
  exact ⟨by rw [Prod.fst_sub];have := h.degree;omega,g,h.divide d l,n⟩

end
end EPI.Incidence.Coble
