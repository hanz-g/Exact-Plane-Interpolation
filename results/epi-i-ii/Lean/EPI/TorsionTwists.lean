import EPI.TorsionTower

/-! A nonzero section in the second twist translates every stable degree piece by two. Only the first two twists require strict lowering at low degree. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

open EPIShared.ActualAtSitesMatrix

variable {k : ℕ}

theorem multiple_degree (u : 0 ≤ a.1) (k : ℕ) : 0 ≤ (k • a).1 := by
  rw [Prod.smul_fst,nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) u

theorem tower_power (p : 0 ≤ a.1) {x : Coord f} (t : x ∈ tower v f a k d) (n : ℕ) :
    x^n ∈ tower v f a (n*k) (n*d) := by
  rw [tower,mul_smul]
  exact layer_power (multiple_degree p k) t n

theorem stable_shift (u : Actual v a f) (h : Prime f) {x : Coord f}
    (p : x ∈ tower v f a 2 0) (z : x ≠ 0)
    (c : Stable v f a k d) (t : Stable v f a (n*2+k) d) :
    Shift (tower v f a k) (tower v f a (n*2+k)) (x^n) d := by
  let := in_domain h
  apply Shift.from_dimension (pow_ne_zero _ z)
  · intro r s
    have e := tower_power u.effective.1 p n
    rw [mul_zero] at e
    rw [tower,add_smul]
    simpa only [zero_add] using layer_mul (multiple_degree u.effective.1 (n*2))
      (multiple_degree u.effective.1 k) e s
  rw [t.size,c.size]

theorem strict_first (u : Actual v a f) (t : Direction f w) :
    Strict (tower v f a 1) (res f (vanishAt w)) := by
  rw [tower,one_smul]
  simpa only [add_zero] using t.strict u le_rfl (full_zero v)

theorem strict_second (u : Actual v a f) (t : Direction f w) (p : Full v a) :
    Strict (tower v f a 2) (res f (vanishAt w)) := by
  rw [tower,two_smul]
  exact t.strict u u.effective.1 p

theorem tower_base (u : Actual v a f) (n : ℕ) :
    finrank K (tower v f a (n+1) 0) + h0 v (n • a) = h0 v ((n+1) • a) := by
  have p := u.full_exact (multiple_degree u.effective.1 (n+1))
  rw [succ_nsmul,add_sub_cancel_right] at p
  rw [tower,layer,twist_zero,succ_nsmul]
  exact p

theorem first_zero (u : Actual v a f) (l : h0 v a = 1) : tower v f a 1 0 = ⊥ := by
  have h := tower_base u 0
  rw [zero_smul,h0_zero,zero_add,one_smul,l] at h
  exact Submodule.finrank_eq_zero.mp (show finrank K (tower v f a 1 0) = 0 by omega)

theorem second_dimension (u : Actual v a f) (l : h0 v a = 1) (q : h0 v (a+a) = 2) :
    finrank K (tower v f a 2 0) = 1 := by
  have h := tower_base u 1
  rw [one_smul,l,show 1+1= (2:ℕ) from rfl,two_smul,q] at h
  omega

end
end EPI.Incidence.Coble.Torsion
