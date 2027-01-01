import EPIEllipticLimitKernel

/-! I §10.3. Keep the actual singleton and second-column identities of the
limiting Fourier matrix, rather than forgetting the preceding column in
EndpointSystem. The double-run trace is an exact field identity. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}
variable {p : Fin (n+1) → K[X]}

theorem Kills.actual_first_endpoint (a : Kills N l Λ ξ p)
    (t : Tied N l i) (d : ¬Second N l i) :
    Λ * value N l ξ p i.rev = (-1)^(len l i) * value N l ξ p i := by
  have r := a.edge i t
  have g := a.inner i t
  rw [column,ite_eq_right d] at r g
  have w := endpoint (a.small i) g
  rw [show value N l ξ p i = _ from ite_eq_left t,column,ite_eq_right d]
  exact (add_eq_zero_iff_eq_neg.mp r).trans (neg_eq_of_add_eq_zero_right w)

theorem Kills.actual_second_endpoint (a : Kills N l Λ ξ p)
    (b : Balanced n h l) (t : Tied N l i) (d : Second N l i) :
    Λ * value N l ξ p i.rev = (-1)^(len l i) *
      (value N l ξ p i - (i.val:K)*ξ*value N l ξ p (prev i)) := by
  have r := a.edge i t
  have u := a.inner (prev i) (d.same.mpr t)
  have w := a.inner i t
  have z := a.small (prev i)
  rw [d.len_eq b,column,ite_eq_right (d.first b)] at u
  rw [d.len_eq b] at z
  rw [column,ite_eq_left d] at w r
  have g := two_endpoints (i.val*ξ) (Nat.lt_succ_iff.mp z) (a.small i) u w
  have q : value N l ξ p (prev i) = (p (prev i)).eval ((len l i:K)+1) := by
    rw [value,ite_eq_left (d.same.mpr t),column,ite_eq_right (d.first b),d.len_eq b,
      Nat.cast_add,Nat.cast_one]
  rw [q,show value N l ξ p i = _ from ite_eq_left t,column,ite_eq_left d]
  exact (add_eq_zero_iff_eq_neg.mp r).trans (neg_eq_of_add_eq_zero_right g)

theorem Balanced.actual_reflected_second (b : Balanced n h l) (e : 2*N = n+h)
    (s : Second N l i) :
    Second N l (prev i).rev ∧ prev ((prev i).rev) = i.rev := by
  have hi : 0 < i.val := s.1
  have hp : (prev i).val = i.val-1 := rfl
  have j : (i.rev).val = n-i.val := by simp
  have k : ((prev i).rev).val = n-(prev i).val := by simp
  have x : prev ((prev i).rev) = i.rev := by
    apply Fin.ext
    change ((prev i).rev).val-1 = i.rev.val
    rw [j,k,hp]
    omega
  refine ⟨⟨by rw [k,hp]; omega,?_⟩,x⟩
  rw [x,j,k,b.reflected (Nat.le_of_lt_succ i.isLt) e,
    b.reflected (Nat.le_of_lt_succ (prev i).isLt) e,s.2]

theorem Balanced.actual_len_reflection (b : Balanced n h l) :
    len l i + len l i.rev = h.toNat := by
  have a := b.positive i.val (Nat.le_of_lt_succ i.isLt)
  have c := b.positive (n-i.val) (by omega)
  have d := b.comp i.val (Nat.le_of_lt_succ i.isLt)
  unfold len
  rw [show i.rev.val = n-i.val by simp]
  omega

theorem Balanced.actual_reflected_sign (b : Balanced n h l) :
    ((-1:K)^len l i) * (-1)^len l i.rev = (-1)^h.toNat := by
  rw [← pow_add,b.actual_len_reflection]

theorem actual_double_run_trace {X Y ε : K} {j k : ℕ}
    (hΛ : Λ ≠ 0) (he : ε^2 = 1) (hn : X ≠ 0 ∨ Y ≠ 0)
    (hy : Λ^2*Y = ε*(Y-(j:K)*ξ*X))
    (hx : Λ^2*X = ε*(X+(k:K)*ξ*Y-(j:K)*(k:K)*ξ^2*X)) :
    2-ε*(Λ^2+(Λ⁻¹)^2) = (j:K)*(k:K)*ξ^2 := by
  have eY : (Λ^2-ε)*Y + ε*(j:K)*ξ*X = 0 := by
    linear_combination hy
  have eX : (Λ^2-ε+ε*(j:K)*(k:K)*ξ^2)*X - ε*(k:K)*ξ*Y = 0 := by
    linear_combination hx
  let d := (Λ^2-ε)*(Λ^2-ε+ε*(j:K)*(k:K)*ξ^2)+ε^2*(j:K)*(k:K)*ξ^2
  have dX : d*X = 0 := by
    unfold d
    linear_combination (Λ^2-ε)*eX + (ε*(k:K)*ξ)*eY
  have dY : d*Y = 0 := by
    unfold d
    linear_combination (Λ^2-ε+ε*(j:K)*(k:K)*ξ^2)*eY - (ε*(j:K)*ξ)*eX
  have d0 : d = 0 := by
    rcases hn with x|y
    · exact (mul_eq_zero.mp dX).resolve_right x
    · exact (mul_eq_zero.mp dY).resolve_right y
  have hp : Λ^4+ε*((j:K)*(k:K)*ξ^2-2)*Λ^2+1=0 := by
    unfold d at d0
    linear_combination d0-he
  have hi : (Λ⁻¹)^2*Λ^2=1 := by
    rw [← mul_pow,inv_mul_cancel₀ hΛ,one_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 hΛ)
  calc
    _ = 2*Λ^2-ε*(Λ^4+1) := by
      rw [sub_mul,mul_assoc,add_mul,hi]
      ring
    _ = _ := by
      linear_combination -ε*hp+((j:K)*(k:K)*ξ^2-2)*Λ^2*he

end
end EPI.Elliptic
