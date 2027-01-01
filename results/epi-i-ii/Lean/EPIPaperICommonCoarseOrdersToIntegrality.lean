import EPIPaperICommonCoarsePivotEvaluation
import EPIPaperICommonCoarseThePivotMatrix

/-! I, §7.5. Allow zero entries. Orders of the signed factors give integrality on each ramified branch. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. Bounds on entries which need not be nonzero, including after ramification. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}

/-- An order lower bound allows the zero section. -/
def OrderBound (x : LaurentSeries K) (a : ℤ) : Prop :=
  ∃ p q, HasOrder p a ∧ InSeries q ∧ x = p*q

theorem HasOrder.bound (h : HasOrder x a) : OrderBound x a :=
  ⟨x,1,h,⟨1,map_one _⟩,(mul_one _).symm⟩

theorem InSeries.bound (h : InSeries x) : OrderBound x 0 :=
  ⟨1,x,HasOrder.one,h,(one_mul _).symm⟩

theorem OrderBound.mul (h : OrderBound x a) (g : OrderBound y b) :
    OrderBound (x*y) (a+b) := by
  obtain ⟨p,q,u,v,rfl⟩ := h
  obtain ⟨r,s,t,w,rfl⟩ := g
  exact ⟨p*r,q*s,u.mul t,v.mul w,by ac_rfl⟩

theorem OrderBound.ramified (h : OrderBound x a) (hm : m ≠ 0) :
    OrderBound (ramify K hm x) (m*a) := by
  obtain ⟨p,_,u,⟨q,rfl⟩,rfl⟩ := h
  exact ⟨_,_,u.ramified hm,⟨_,(ramify_series hm q).symm⟩,map_mul _ _ _⟩

theorem OrderBound.integral (h : OrderBound x a) (e : 0 ≤ a) : InSeries x := by
  obtain ⟨p,q,u,v,rfl⟩ := h
  exact (u.integral e).mul v
end

section
/-! I, §7.5. Divisibility gives an order lower bound and thus an integral normalized entry. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}

theorem OrderBound.pow (h : OrderBound x a) (n : ℕ) : OrderBound (x^n) (n*a) := by
  obtain ⟨p,_,v,⟨q,rfl⟩,rfl⟩ := h
  rw [mul_pow]
  exact ⟨_,_,v.pow n,⟨q^n,map_pow _ _ _⟩,rfl⟩

theorem OrderBound.of_dvd {T : Type*} [CommRing T] {f g : T}
    (φ : T →+* LaurentSeries K) (e : ∀ k, InSeries (φ k)) (h : OrderBound (φ f) a)
    (d : f ∣ g) : OrderBound (φ g) a := by
  obtain ⟨q,rfl⟩ := d
  rw [map_mul]
  simpa only [add_zero] using h.mul (e q).bound

theorem OrderBound.monomial_integral (h : OrderBound x a) (hm : m ≠ 0) (v : 0 ≤ b + m*a) :
    InSeries (param K ^ b * ramify K hm x) :=
  ((order_param K b).bound.mul (h.ramified hm)).integral v

theorem HasOrder.finite_product {ι : Type*} (s : Finset ι)
    (p : ι → LaurentSeries K) (d : ι → ℤ)
    (v : ∀ i, HasOrder (p i) (d i)) : HasOrder (∏ i ∈ s, p i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasOrder.one (K:=K))
  | insert i s h ih => rw [Finset.prod_insert h,Finset.sum_insert h];exact (v i).mul ih
end

section
/-! I, §7.5. Translate the four orders into integrality of the actual normalized pivot pair. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
variable {t : (LaurentSeries K)ˣ} {i j k : ℤ} {l : ℕ}

structure PivotOrders (t : (LaurentSeries K)ˣ) (x y : LaurentSeries K)
    (i j k : ℤ) (l : ℕ) : Prop where
  unit : HasOrder (t:LaurentSeries K) i
  lower : OrderBound x j
  upper : OrderBound y k
  residual : OrderBound (1+x*y) l

theorem PivotOrders.integral (h : PivotOrders t x y i j k l)
    (s : RowShift) (q : s.Sufficient i j k l) {d e : ℤ}
    (p : s.a = a-d) (r : s.b = b-d) (v : e = a+b-d) :
    IntegralPair (normalized (extendPair (ramify K s.pos.ne') (pivot t y x)) a b d e) := by
  subst e
  obtain ⟨g₀,g₁,g₂,g₃⟩ := row_entries (t:LaurentSeries K) y x
    ((↑t⁻¹:LaurentSeries K)*(1+x*y))
  intro c u
  rw [normalized_entry,extendPair_std]
  simp only [Function.comp_apply,pivot]
  rcases q with ⟨h₀,h₁,h₂,h₃⟩
  rw [p] at h₀ h₃
  rw [r] at h₁ h₂
  cases c <;> cases u <;> simp only [g₀,g₁,g₂,g₃,Bool.false_eq_true,ite_false,ite_true]
  · exact h.unit.bound.monomial_integral _ h₀
  · exact h.lower.monomial_integral _ h₁
  · exact h.upper.monomial_integral _ (by linarith only [h₂])
  rw [Units.val_inv_eq_inv_val]
  apply (h.unit.inv.bound.mul h.residual).monomial_integral
  linarith only [h₃]
end

section
/-! I, §7.5. Compute the orders of products of signed powers at finite points and at infinity. -/
open Pole
variable {K : Type u} [Field K] {x y : LaurentSeries K} {a b : ℤ} {m : ℕ}
open Polynomial
variable {z : Fin 3 → K} (c : Away z (LaurentSeries K))

theorem Away.prod_order (d : Fin 3 → ℤ)
    (e : ∀ i, HasOrder (c.φ (X-C (z i))) (d i)) (p : Fin 3 → ℤ) :
    HasOrder (c.prod p : LaurentSeries K) (∑ i, p i * d i) := by
  rw [c.val_prod]
  refine HasOrder.finite_product _ _ _ ?_
  intro i
  rw [Units.val_zpow_eq_zpow_val,IsUnit.unit_spec]
  exact (e i).zpow _

theorem Away.finite_order (j : Fin 3)
    (e : ∀ i, HasOrder (c.φ (X-C (z i))) (if i = j then 1 else 0))
    (p : Fin 3 → ℤ) : HasOrder (c.prod p : LaurentSeries K) (p j) := by
  simpa [mul_ite] using c.prod_order _ e p

theorem Away.last_order (e : ∀ i, HasOrder (c.φ (X-C (z i))) (-1))
    (p : Fin 3 → ℤ) : HasOrder (c.prod p : LaurentSeries K) (-(∑ i, p i)) := by
  simpa [Finset.sum_neg_distrib] using c.prod_order (fun _ => -1) e p
end

end
end EPI.FastChain.Coarse
