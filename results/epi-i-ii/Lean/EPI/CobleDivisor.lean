import EPI.CobleSlack

/-! The exact marked divisor of a nonzero polynomial and its compatibility with products and the bounds in the jet system. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K}

theorem actual_exists (v : Ten → K × K) (h : f ≠ 0) : ∃ a, Actual v a f := by
  choose m t using fun i => exact_exists (v i) h
  refine ⟨(f.totalDegree,fun i => (m i : ℤ)),h,rfl,fun _ => Int.natCast_nonneg _,fun i => ?_⟩
  simpa [ordersOf] using t i

theorem Actual.unique (h : Actual v a f) (t : Actual v b f) : a = b := by
  refine Prod.ext (h.degree.symm.trans t.degree) (funext fun i => ?_)
  have e := (h.order i).unique (t.order i)
  unfold ordersOf at e
  have := h.positive i
  have := t.positive i
  omega

theorem Actual.mul (h : Actual v a f) (t : Actual v b g) : Actual v (a+b) (f*g) := by
  refine ⟨mul_ne_zero h.nz t.nz,?_,fun i => add_nonneg (h.positive i) (t.positive i),?_⟩
  · rw [totalDegree_mul_of_isDomain h.nz t.nz,Nat.cast_add,h.degree,t.degree,Prod.fst_add]
  intro i
  have e : ordersOf (a+b) i = ordersOf a i + ordersOf b i := by
    simp only [ordersOf,Prod.snd_add,Pi.add_apply]
    have := h.positive i
    have := t.positive i
    omega
  rw [e]
  exact (h.order i).mul (t.order i)

theorem actual_unit (v : Ten → K × K) (h : IsUnit f) : Actual v 0 f :=
  ⟨h.ne_zero,by rw [unit_degree h];rfl,fun _ => le_rfl,fun i => unit_order _ h⟩

theorem Actual.bounds (u : Actual v a f) (d : 0 ≤ b.1) (l : f ∈ sections v b) :
    a.1 ≤ b.1 ∧ ∀ i, b.2 i ≤ a.2 i := by
  obtain ⟨y,t⟩ := mem_sections.mp l
  refine ⟨by rw [← u.degree];omega,fun i => ?_⟩
  have j := (u.order i).le (t i)
  unfold ordersOf at j
  have := u.positive i
  omega

theorem Effective.actual (h : Effective v a) :
    ∃ b f, Actual v b f ∧ b.1 ≤ a.1 ∧ ∀ i, a.2 i ≤ b.2 i := by
  obtain ⟨d,f,l,t⟩ := h
  obtain ⟨b,u⟩ := actual_exists v t
  exact ⟨b,f,u,u.bounds d l⟩

end
end EPI.Incidence.Coble
