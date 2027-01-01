import EPI.TailFrame

/-! Integral future projections and their null rays. The two statements about effective primes are explicit hypotheses. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

namespace Class

def projection (R : Class) : Class := ⟨R.d-3*R.k,R.m-R.k,fun i => R.n i-R.k⟩
def times (x : ℤ) (R : Class) : Class := ⟨x*R.d,x*R.m,fun i => x*R.n i⟩

structure Future (R : Class) : Prop where
  degree : 0 < R.d-3*R.k
  causal : 0 ≤ R.v

structure PrimeGeometry (R : Class) : Prop extends Future R where
  arithmeticGenus : -2 ≤ R.sq+R.k
  null : 0 < R.k → R.v = 0 → R.k = 1
  cusp : ∀ t : ℤ, 0 < t → R.projection = F.times t → R.k ≤ 0

variable {R : Class}

theorem Future.numbers (g : R.Future) :
    0 ≤ R.p ∧ 0 ≤ R.q ∧ 0 < R.p + 5*R.q := by
  have i := g.degree
  have u : 0 < R.p + 5*R.q := by unfold p q k at *; omega
  have t : 0 ≤ R.p*R.q := by linarith only [R.plane,g.causal]
  refine ⟨?_,?_,u⟩
  · by_contra! y
    exact (not_lt.mpr t) (mul_neg_of_neg_of_pos y (by omega))
  · by_contra! y
    exact (not_lt.mpr t) (mul_neg_of_pos_of_neg (by omega) y)

theorem Future.first_ray (g : R.Future) (h : R.p = 0) :
    ∃ t : ℤ, 0 < t ∧ R.q = 9*t ∧ R.projection = F.times t := by
  have b : 9*R.v = 2*R.p*R.q := by
    have u := R.plane
    have e := g.causal
    rw [h,mul_zero,zero_mul] at u ⊢
    omega
  have i := g.numbers
  have f := R.symmetric b 0
  let t := R.q/9
  have j : 0 < t ∧ R.q = 9*t := by unfold t; unfold p q at *; omega
  refine ⟨t,j.1,j.2,?_⟩
  simp only [projection,F,times,mk.injEq]
  refine ⟨?_,?_,funext fun a => ?_⟩
  · unfold p q k at *; omega
  · unfold p q k at *; omega
  · have := R.symmetric b a
    unfold p q k at *
    omega

theorem PrimeGeometry.prime (g : R.PrimeGeometry) : Prime R.p R.q R.k R.v := by
  have h := g.toFuture.numbers
  refine ⟨h.1,h.2.1,g.causal,R.even,?_,R.plane,?_,?_⟩
  · unfold v
    linarith only [g.arithmeticGenus]
  · intro i j
    refine ⟨g.null i j,?_⟩
    by_contra f
    obtain ⟨t,a,_,b⟩ := g.toFuture.first_ray (by omega)
    exact (not_lt.mpr (g.cusp t a b)) i
  · intro e
    obtain ⟨t,a,b,_⟩ := g.toFuture.first_ray e
    omega

end Class

end
end EPI.Tail
