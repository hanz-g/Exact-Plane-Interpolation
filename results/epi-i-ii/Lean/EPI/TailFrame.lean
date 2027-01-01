import EPI.TailIntersection

/-! The signed ten-point intersection lattice D(d;m₀,m₁,…,m₉) in the residual frame. The projected-square bound is the variance of the last nine multiplicities. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

structure Class where
  d : ℤ
  m : ℤ
  n : Fin 9 → ℤ

namespace Class

def total (R : Class) := ∑ i, R.n i
def norm (R : Class) := ∑ i, (R.n i)^2
def inner (R T : Class) := R.d*T.d - R.m*T.m - ∑ i, R.n i*T.n i
def sq (R : Class) := R.d^2-R.m^2-R.norm
def k (R : Class) := -3*R.d+R.m+R.total
def v (R : Class) := R.sq+R.k^2
def p (R : Class) := 15*R.d-9*R.m-4*R.total
def q (R : Class) := 3*R.d-R.total
def K : Class := ⟨-3,-1,fun _ => -1⟩
def F : Class := ⟨15,9,fun _ => 4⟩
def F₁ : Class := ⟨3,0,fun _ => 1⟩

variable (R : Class)

theorem self : R.inner R = R.sq := by simp only [inner,sq,norm,pow_two]
theorem canonical : K.inner R = R.k := by
  simp only [K,inner,k,total,neg_one_mul,sum_neg_distrib]; ring
theorem first : F.inner R = R.p := by
  simp only [F,inner,p,total,mul_sum]
theorem second : F₁.inner R = R.q := by
  simp only [F₁,inner,q,total,one_mul,zero_mul,sub_zero]

theorem variance :
    (∑ i, (9*R.n i-R.total)^2) = 9*(2*R.p*R.q-9*R.v) := by
  calc
    _ = ∑ i, (81*(R.n i)^2 - (18*R.total)*R.n i + R.total^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = 81*R.norm-18*R.total*R.total+9*R.total^2 := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const]
      simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,norm,total]
    _ = _ := by unfold p q v sq k; ring

theorem plane : 9*R.v ≤ 2*R.p*R.q := by
  have t : 0 ≤ ∑ i, (9*R.n i-R.total)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [variance] at t
  omega

theorem symmetric (z : 9*R.v = 2*R.p*R.q) (i : Fin 9) : 9*R.n i = R.total := by
  have u := R.variance
  rw [z,sub_self,mul_zero] at u
  have w := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp u i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp w)

private theorem parity' (a : ℤ) : 2 ∣ a^2-a := by
  have := parity a
  rw [show a*(a+1) = a^2+a by ring] at this
  omega

theorem even : 2 ∣ R.v := by
  have n : 2 ∣ R.norm - R.total := by
    rw [norm,total,← sum_sub_distrib]
    exact dvd_sum fun _ _ => parity' _
  have f := parity' R.d
  have g := parity' R.m
  have t := parity' R.k
  unfold v sq k at *
  omega

end Class

end
end EPI.Tail
