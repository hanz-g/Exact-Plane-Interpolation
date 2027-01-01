import EPIPaperICommonFiniteMarkInfiniteQuotient
import EPIPaperICommonFiniteMarkInverseBound

/-! Interchanging the two short multiplicities makes the period square non-invariant in at least one orientation. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! Interchange the two short nodes. The period is multiplied by the exact power of one non-torsion unit. -/
def swap : Equiv.Perm (Fin 9) := Equiv.swap 4 5

theorem commute (i : Fin 9) : swap (flip i) = flip (swap i) := by
  fin_cases i <;> rfl

theorem swap_factor (x y : ℤ) :
    nodeWeight 4 ^ y * nodeWeight 5 ^ x =
    nodeWeight 4 ^ x * nodeWeight 5 ^ y * quotient ^ (y-x) := by
  rw [quotient,div_zpow,div_eq_mul_inv,← zpow_neg]
  rw [neg_sub,mul_mul_mul_comm,← zpow_add₀ (nodeWeight_ne 4),
    ← zpow_add₀ (nodeWeight_ne 5),add_sub_cancel,add_sub_cancel]

theorem exchange (m : Fin 9 → ℤ) :
    ∏ i, nodeWeight i ^ m (swap i) =
      (∏ i, nodeWeight i ^ m i) * quotient ^ (m 5 - m 4) := by
  rw [unroll,unroll]
  conv_lhs =>
    enter [2,2,2,2]
    rw [← mul_assoc]
    change nodeWeight 4 ^ m 5 * nodeWeight 5 ^ m 4 * _
    rw [swap_factor]
  ac_rfl

theorem exchanged_period {D' : Coble.Div} {σ' : Fin 9 → Fin 9}
    (p : D'.1+4*(numbers D').x = D.1+4*(numbers D).x)
    (h : ∀ i, marks D' σ' i = marks D σ (swap i)) (n : ℤ) :
    scalar D' n σ' = scalar D n σ * quotient ^ (marks D σ 5 - marks D σ 4) := by
  rw [scalar_formula D' n 0,scalar_formula D n 0,p]
  simp only [sub_zero]
  change _ * (∏ i, nodeWeight i ^ marks D' σ' i) = _
  simp_rw [h]
  rw [exchange,mul_assoc]
  rfl
end

section
/-! Of the two admissible short-node orientations at least one moves the period square. -/
theorem quotient_ne : quotient ≠ 0 := div_ne_zero (nodeWeight_ne _) (nodeWeight_ne _)

theorem distinct_power {p : ℤ} (v : p ≠ 0) : (quotient ^ p)^2 ≠ (quotient ^ (-p))^2 := by
  intro h
  apply quotient_zorder (p*(2:ℤ)-(-p)*2) (by omega)
  rw [zpow_sub₀ quotient_ne,zpow_mul,zpow_mul,zpow_ofNat,zpow_ofNat,h,
    div_self (pow_ne_zero _ (zpow_ne_zero _ quotient_ne))]

theorem choose_orientation {D' : Coble.Div} {σ' : Fin 9 → Fin 9}
    (p : D'.1+4*(numbers D').x = D.1+4*(numbers D).x)
    (h : ∀ i, marks D' σ' i = marks D σ (swap i)) (q : marks D σ 5 ≠ marks D σ 4) :
    Moved D σ ∨ Moved D' σ' := by
  have u : ∀ i, marks D' (σ' ∘ flip) i = marks D (σ ∘ flip) (swap i) := by
    intro i
    change marks D' σ' (flip i) = marks D σ (flip (swap i))
    rw [h,commute]
  have w : marks D (σ ∘ flip) 5 - marks D (σ ∘ flip) 4 =
      -(marks D σ 5 - marks D σ 4) := neg_sub _ _ |>.symm
  unfold Moved square
  by_cases e : scalar D 0 σ ^ 2 = scalar D 0 (σ ∘ flip) ^ 2
  · right
    rw [exchanged_period p h,exchanged_period p u,w,mul_pow,mul_pow,e]
    exact fun z => distinct_power (sub_ne_zero.mpr q)
      (mul_left_cancel₀ (pow_ne_zero _ (reflected_period D 0 σ).ne.2) z)
  exact Or.inl e
end

end
end EPI.Elliptic.FiniteMark
