import EPI.TailRays

/-! Equations of the integral residual classes. No divisibility of L or S is imposed separately. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

namespace Class

structure Frame (D : Class) (l S k : ℤ) : Prop where
  degree : D.d = 5*l+S+3*k
  marked : D.m = 3*l+k
  others : ∀ i, 3*D.n i = 4*l+S+3*k

def minusK (D : Class) : Class := ⟨D.d+3,D.m+1,fun i => D.n i+1⟩
def subtractF (D : Class) (j : ℤ) : Class := ⟨D.d-15*j,D.m-9*j,fun i => D.n i-4*j⟩
def term (d m a b : ℤ) : Class :=
  ⟨d-67*a-6*b,m-23*a-b,fun _ => m-21*a-2*b⟩

variable {D : Class} {l S k : ℤ}

theorem Frame.shift (g : D.Frame l S k) : D.minusK.Frame l S (k+1) := by
  obtain ⟨x,y,z⟩ := g
  constructor
  · simp only [minusK]; omega
  · simp only [minusK]; omega
  · intro i; have := z i; simp only [minusK]; omega

theorem Frame.subtract (g : D.Frame l S k) (j : ℤ) :
    (D.subtractF j).Frame (l-3*j) S k := by
  obtain ⟨x,y,z⟩ := g
  constructor
  · simp only [subtractF]; omega
  · simp only [subtractF]; omega
  · intro i; have := z i; simp only [subtractF]; omega

theorem Frame.intersection (g : D.Frame l S k) (R : Class) :
    3*D.inner R = l*R.p+S*R.q-3*k*R.k := by
  have t : 3*(∑ i, D.n i*R.n i) = (4*l+S+3*k)*R.total := by
    rw [total,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,g.others i]
  rw [inner,g.degree,g.marked]
  unfold p q Class.k
  linarith only [t]

theorem Frame.coords (g : D.Frame l S k) : D.k = k ∧ D.p = 3*S ∧ D.q = 3*l := by
  have u : 3*D.total = 9*(4*l+S+3*k) := by
    rw [total,mul_sum]
    simp only [g.others,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have := g.degree
  have := g.marked
  unfold Class.k p q
  omega

theorem Frame.square (g : D.Frame l S k) : D.sq = 2*l*S-k^2 := by
  have f := g.intersection D
  rw [self,g.coords.1,g.coords.2.1,g.coords.2.2] at f
  linarith only [f]

theorem Frame.nef_big (g : D.Frame l S k) (i : 0 < l) (j : 0 < S)
    (a : Adjoint l S (k+1)) :
    0 < D.minusK.sq ∧ ∀ R : Class, R.PrimeGeometry → 0 ≤ D.minusK.inner R := by
  rw [g.shift.square]
  refine ⟨sub_pos.mpr a.2.2.1,fun R r => ?_⟩
  linarith only [g.shift.intersection R,r.prime.intersection i j a]

theorem Frame.euler (g : D.Frame l S k) : 1+(D.sq-D.k)/2 = index l S k := by
  rw [g.square,g.coords.1,show 2*l*S-k^2-k = 2*l*S-k*(k+1) by ring]
  have := index_double l S k
  omega

theorem Frame.axis (g : D.Frame l 0 k) : 3 ∣ l := by
  have := g.others 0
  omega

end Class

end
end EPI.Tail
