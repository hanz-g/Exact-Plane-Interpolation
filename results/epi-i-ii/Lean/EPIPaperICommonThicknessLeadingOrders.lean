import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-! I, §7.1. Degree zero for the leading rational function, with the two signed end orders. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. The two orders of a leading coefficient on an internal component. -/
open SchemeWeilDivisor WeilDivisor
variable [AlgebraicGeometry.IsIntegral E] [AlgebraicGeometry.IsNoetherian E]

/-- A principal divisor on a smooth proper component with possible poles only
at two rational points has nonpositive total order at those two points. -/
theorem two_orders (K : Type u) [Field K] [E.Over (Spec (.of K))]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
    {P Q : E} (uP : Order.coheight P = 1) (uQ : Order.coheight Q = 1) (pq : P ≠ Q)
    (dP : (E ↘ Spec (.of K)).residueDegree P = 1)
    (dQ : (E ↘ Spec (.of K)).residueDegree Q = 1)
    {f : E.functionField} (hf : f ≠ 0)
    (h : ∀ x : E, Order.coheight x = 1 → x ≠ P → x ≠ Q → 0 ≤ E.ord f x) :
    E.ord f P + E.ord f Q ≤ 0 := by
  let p : CodimensionOnePoint E := ⟨P,uP⟩
  let q : CodimensionOnePoint E := ⟨Q,uQ⟩
  have ne : p ≠ q := fun e => pq (congrArg Subtype.val e)
  let g := Additive.ofMul (Units.mk0 f hf)
  let D := (WeilDivisor.OrderSystem.ofScheme E).principalDivisor g
  have hn : 0 ≤ D - E.ord f P • ofPoint p - E.ord f Q • ofPoint q := by
    rw [nonneg_iff]
    intro x
    rw [coeff_sub,coeff_sub,coeff_zsmul,coeff_zsmul,SchemeWeilDivisor.coeff_principalDivisor]
    change 0 ≤ E.ord f x.val - _ - _
    by_cases a : x = p
    · subst x
      rw [coeff_ofPoint_self,coeff_ofPoint_of_ne ne]
      simp [p]
    rw [coeff_ofPoint_of_ne a,mul_zero,sub_zero]
    by_cases b : x = q
    · subst x
      simp [q]
    rw [coeff_ofPoint_of_ne b,mul_zero,sub_zero]
    exact h x x.property (fun t => a (Subtype.ext t)) (fun t => b (Subtype.ext t))
  have r := relativeDegree_nonneg (E ↘ Spec (.of K)) hn
  rw [map_sub,map_sub,map_zsmul,map_zsmul,relativeDegree_ofPoint,relativeDegree_ofPoint,
    relativeDegree_principalDivisor_of_smooth K] at r
  simp only [p,q,dP,dQ,Nat.cast_one,zsmul_eq_mul,mul_one,Int.cast_id] at r
  omega
end

section
/-! I, §7.1. A denominator of order a and a numerator vanishing to order b give the signed bound. -/
variable [AlgebraicGeometry.IsIntegral E] [IsLocallyNoetherian E] {x : E}
open TauCeti.AlgebraicGeometry.Scheme

theorem order_bound {f : E.functionField} (hf : f ≠ 0)
    (h : Order.coheight x = 1) {t : E.presheaf.stalk x}
    (ht : maximalIdeal _ = Ideal.span {t}) {a b : ℕ} {s : E.presheaf.stalk x}
    (e : (algebraMap _ E.functionField t)^a * f =
      (algebraMap _ E.functionField t)^b * algebraMap _ E.functionField s) :
    (b : ℤ) - a ≤ E.ord f x := by
  let j := algebraMap (E.presheaf.stalk x) E.functionField
  have o : E.ord (j t) x = 1 :=
    ord_algebraMap_stalk_eq_one h (specializes_refl x) (by
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      exact ht)
  have t₀ : j t ≠ 0 := by
    intro z
    rw [z,AlgebraicGeometry.Scheme.ord_zero,Pi.zero_apply] at o
    contradiction
  have s₀ : j s ≠ 0 := by
    intro z
    exact mul_ne_zero (pow_ne_zero a t₀) hf (e.trans (by rw [z,mul_zero]))
  have w := congrArg (fun g => E.ord g x) e
  change E.ord ((j t)^a * f) x = E.ord ((j t)^b * j s) x at w
  rw [E.ord_mul (pow_ne_zero _ t₀) hf,E.ord_mul (pow_ne_zero _ t₀) s₀,
    E.ord_pow,E.ord_pow,o,mul_one,mul_one] at w
  have l : 0 ≤ E.ord (j s) x := ord_algebraMap_stalk_nonneg h (specializes_refl x) s
  omega
end

end
end EPI.FastChain.Thickness
