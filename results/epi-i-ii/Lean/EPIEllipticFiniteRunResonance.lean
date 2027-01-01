import EPIEllipticFiniteEndpointTrace
import EPI.PeriodRow

/-! I §10.3: an actual reflected run of two tied columns forces the stated
trace resonance with its two original column indices. A singleton can only
have unit-square multiplier. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}
variable {p : Fin (n+1) → K[X]}

theorem Kills.actual_singleton_square (a : Kills N l Λ ξ p)
    (b : Balanced n h l) (e : 2*N = n+h) (t : Tied N l i)
    (s : ¬Second N l i) (s' : ¬Second N l i.rev)
    (hf : value N l ξ p i ≠ 0) : Λ^2 = 1 ∨ Λ^2 = -1 := by
  let f := value N l ξ p
  have e1 : Λ*f i.rev = (-1)^len l i*f i := a.actual_first_endpoint t s
  have e2 := a.actual_first_endpoint ((b.tied_rev e).mpr t) s'
  rw [Fin.rev_rev] at e2
  have q : Λ^2*f i = ((-1:K)^len l i)*(-1)^len l i.rev*f i := by
    linear_combination Λ*e2 + ((-1:K)^len l i.rev)*e1
  rw [b.actual_reflected_sign] at q
  have r := mul_right_cancel₀ hf q
  have he : ((-1:K)^h.toNat)^2 = 1 := by
    rw [pow_two,← mul_pow]
    norm_num
  rw [r]
  exact sq_eq_one_iff.mp he

theorem actual_reflected_run_index_bounds (s : Second N l i) :
    n ≤ i.val*((prev i).rev).val ∧ 4*(i.val*((prev i).rev).val) ≤ (n+1)^2 := by
  let j := ((prev i).rev).val
  have hj : j = n-(i.val-1) := by
    change (prev i).rev.val = _
    simp [prev]
  have hi := s.1
  have hiB := i.isLt
  have hpos : 0 < j := by omega
  have hSum : (i.val:ℤ)+(j:ℤ) = (n:ℤ)+1 := by omega
  have hProd : 0 ≤ ((i.val:ℤ)-1)*((j:ℤ)-1) :=
    mul_nonneg (by omega) (by omega)
  have hLo : (n:ℤ) ≤ (i.val:ℤ)*(j:ℤ) := by
    nlinarith only [hProd,hSum]
  have hSq := congrArg (fun z : ℤ => z^2) hSum
  have hHi : 4*((i.val:ℤ)*(j:ℤ)) ≤ ((n:ℤ)+1)^2 := by
    nlinarith only [sq_nonneg ((i.val:ℤ)-(j:ℤ)),hSq]
  exact ⟨by exact_mod_cast hLo,by exact_mod_cast hHi⟩

theorem Kills.actual_double_run_resonance (a : Kills N l Λ ξ p)
    (b : Balanced n h l) (e : 2*N = n+h) (hΛ : Λ ≠ 0)
    (s : Second N l i) (t : Tied N l i)
    (hn : value N l ξ p (prev i) ≠ 0 ∨ value N l ξ p i ≠ 0) :
    ∃ A : ℕ, n ≤ A ∧ 4*A ≤ (n+1)^2 ∧
      (2+(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2 ∨
        2-(Λ^2+(Λ⁻¹)^2) = (A:K)*ξ^2) := by
  let j := prev i
  let i' := j.rev
  let j' := i.rev
  let f := value N l ξ p
  let ε : K := (-1)^h.toNat
  have r : Second N l i' ∧ prev i' = j' := b.actual_reflected_second e s
  have tj := s.same.mpr t
  have ti' : Tied N l i' := (b.tied_rev (i:=j) e).mpr tj
  have tj' : Tied N l j' := (b.tied_rev (i:=i) e).mpr t
  have d : ¬Second N l j := s.first b
  have d' : ¬Second N l j' := by
    rw [← r.2]
    exact r.1.first b
  have e1 : Λ*f i' = (-1)^len l j*f j := a.actual_first_endpoint tj d
  have e2 : Λ*f j' = (-1)^len l i*(f i-(i.val:K)*ξ*f j) :=
    a.actual_second_endpoint b t s
  have e3 := a.actual_first_endpoint tj' d'
  change Λ*f j'.rev = (-1)^len l j'*f j' at e3
  rw [show j'.rev = i by simp [j']] at e3
  have e4 := a.actual_second_endpoint b ti' r.1
  change Λ*f i'.rev = (-1)^len l i'*(f i'-(i'.val:K)*ξ*f (prev i')) at e4
  rw [show i'.rev = j by simp [i'],r.2] at e4
  have se1 : ((-1:K)^len l j')*(-1)^len l i = ε := by
    rw [mul_comm]
    exact b.actual_reflected_sign (i:=i)
  have se2 : ((-1:K)^len l i')*(-1)^len l j = ε := by
    rw [mul_comm]
    exact b.actual_reflected_sign (i:=j)
  have se3 : ((-1:K)^len l i')*(-1)^len l i = -ε := by
    have se := se2
    have hLen : len l j = len l i+1 := s.len_eq b
    rw [hLen,pow_succ] at se
    linear_combination -se
  have he : ε^2 = 1 := by
    unfold ε
    rw [pow_two,← mul_pow]
    norm_num
  have hy : Λ^2*f i = (((-1:K)^len l j')*(-1)^len l i)*
      (f i-(i.val:K)*ξ*f j) := by
    linear_combination Λ*e3 + ((-1:K)^len l j')*e2
  rw [se1] at hy
  have hx0 : Λ^2*f j = (((-1:K)^len l i')*(-1)^len l j)*f j -
      (((-1:K)^len l i')*(-1)^len l i)*(i'.val:K)*ξ*(f i-(i.val:K)*ξ*f j) := by
    linear_combination Λ*e4+((-1:K)^len l i')*e1-
      (((-1:K)^len l i')*(i'.val:K)*ξ)*e2
  rw [se2,se3] at hx0
  have hx : Λ^2*f j = ε*(f j+(i'.val:K)*ξ*f i-(i.val:K)*(i'.val:K)*ξ^2*f j) := by
    linear_combination hx0
  have trace := actual_double_run_trace (X:=f j) (Y:=f i) (j:=i.val) (k:=i'.val)
    (ξ:=ξ) hΛ he hn hy hx
  obtain ⟨hLo,hHi⟩ := actual_reflected_run_index_bounds s
  refine ⟨i.val*i'.val,hLo,hHi,?_⟩
  rw [Nat.cast_mul]
  rcases sq_eq_one_iff.mp he with h|h
  · right
    rw [h,one_mul] at trace
    exact trace
  · left
    rw [h,neg_one_mul,sub_neg_eq_add] at trace
    exact trace

end
end EPI.Elliptic
