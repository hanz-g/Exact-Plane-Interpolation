import EPI.AdjointInitialOrder

/-! Exact multiplicativity for a prime directional factor, or for ordinary
order. A strict minimum in the first component prevents all cancellation. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {l : R K} {p : K × K}

theorem Exact.mul (a : Exact l n f) (b : Exact l m g) (p : l = 0 ∨ Prime l) :
    Exact l (n+m) (f*g) := by
  refine ⟨a.1.mul b.1,fun w => ?_⟩
  obtain ⟨i,t,x,r⟩ := a.first
  obtain ⟨j,v,y,s⟩ := b.first
  rw [show n+1-i = n-i+1 by omega] at x
  rw [show m+1-j = m-j+1 by omega] at y
  have z := exact_power_mul p (a.1 i) (b.1 j) x y
  rw [show n-i+(m-j)+1 = n+m+1-(i+j) by omega] at z
  have e : (i,j) ∈ Finset.antidiagonal (i+j) := Finset.mem_antidiagonal.mpr rfl
  have q := w (i+j)
  rw [convolution,← Finset.add_sum_erase _ _ e] at q
  have h : l^(n+m+1-(i+j)) ∣ ∑ u ∈ (Finset.antidiagonal (i+j)).erase (i,j),
      top u.1 f * top u.2 g := by
    refine Finset.dvd_sum fun u hu => ?_
    rw [Finset.mem_erase,Finset.mem_antidiagonal] at hu
    exact higher_term a.1 b.1 r s u hu.2 hu.1
  exact z ((dvd_add_left h).mp q)

theorem Exact.iff (h : Exact l n f) : Weight l m f ↔ m ≤ n :=
  ⟨fun e => le_of_not_gt (fun t => h.2 (e.mono t)),h.1.mono⟩

theorem power_degree (e : f ≠ 0) (n : ℕ) :
    (f^n).totalDegree = n*f.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ e) e,ih,Nat.succ_mul]

theorem weight_bound (e : l = 0 ∨ Prime l) (a : f ≠ 0) (h : Weight l n f) :
    n ≤ 2 * f.totalDegree := by
  by_contra! k
  have z := h f.totalDegree
  rcases e with rfl|p
  · rw [zero_pow (by omega : n-f.totalDegree ≠ 0),zero_dvd_iff] at z
    exact high_ne a z
  have t := degree_dvd (high_ne a) z
  rw [(homogeneousComponent_isHomogeneous ..).totalDegree (high_ne a),
    power_degree p.ne_zero] at t
  have u : 1 ≤ l.totalDegree :=
    Nat.pos_of_ne_zero fun c => p.not_isUnit (constant_unit p.ne_zero c)
  have r := Nat.mul_le_mul_left (n-f.totalDegree) u
  rw [mul_one] at r
  omega

theorem order_exists (e : l = 0 ∨ Prime l) (a : f ≠ 0) :
    ∃ n, Exact l n f := by
  classical
  let P (i : ℕ) := Weight l i f
  let k := Nat.findGreatest P (2*f.totalDegree)
  have h : P 0 := low _ _
  exact ⟨k,Nat.findGreatest_spec (Nat.zero_le _) h,
    fun b => Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (weight_bound e a b) b⟩

end
end EPI.Adjoint
