import EPIPaperICommonPoleRegularWeight
import EPIPaperICommonFirstRankSpecialFiber

/-! I, §7.1. The resulting numerator has the three stated factors and the degree imposed by the fourth end, for both families. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Compute the order at infinity and the change of common denominator with signed exponents. -/
variable {b : Fin 3 → K} {p q : Fin 3 → ℤ}

theorem finite_power_degree (a : K) (n : ℕ) :
    (rat (X-C a) ^ n).intDegree = (n:ℤ) := by
  rw [rat,← map_pow,RatFunc.intDegree_polynomial,natDegree_pow,natDegree_X_sub_C,mul_one]

theorem signed_degree (a : K) (n : ℤ) :
    (rat (X-C a) ^ n).intDegree = n := by
  cases n with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,finite_power_degree]
  | negSucc i =>
    rw [zpow_negSucc,RatFunc.intDegree_inv,finite_power_degree]
    omega

theorem weight_degree (b : Fin 3 → K) (p : Fin 3 → ℤ) :
    (weight b p).intDegree = ∑ j, p j := by
  let F := fun j => rat (X-C (b j)) ^ p j
  have h (j : Fin 3) : F j ≠ 0 :=
    zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _))
  change (∏ j, F j).intDegree = _
  rw [Fin.prod_univ_three,Fin.sum_univ_three,
    RatFunc.intDegree_mul (mul_ne_zero (h 0) (h 1)) (h 2),
    RatFunc.intDegree_mul (h 0) (h 1)]
  simp only [F,signed_degree]

theorem weight_shift (a : p ≤ q) (b : Fin 3 → K) :
    weight b q = rat (∏ j, (X-C (b j)) ^ (q j-p j).toNat) * weight b p := by
  have v : weight b (q-p) = rat (∏ j, (X-C (b j)) ^ (q j-p j).toNat) := by
    rw [weight,rat,map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_pow,Pi.sub_apply,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (a i))]
  rw [← v,← weight_add,sub_add_cancel]
end

section
/-! I, §7.1. Factor the cleared numerator by the exact three root powers and compute its degree. The vanishing column requires no order at infinity. -/
variable {b : Fin 3 → K} {p q : Fin 3 → ℤ}

theorem finite.factor (a : finite b p r) (hb : Function.Injective b) (v : p ≤ q) :
    (∏ j, (X-C (b j)) ^ (q j-p j).toNat) * (weight b p * r).num =
      (weight b q * r).num := by
  have u := (a.clear hb)
  have e : rat ((∏ j, (X-C (b j)) ^ (q j-p j).toNat) * (weight b p * r).num) =
      weight b q * r := by
    unfold rat at u ⊢
    rw [map_mul,u,weight_shift v,mul_assoc]
  exact (RatFunc.num_algebraMap _).symm.trans (congrArg RatFunc.num e)

theorem finite.common (a : finite b p r) (hb : Function.Injective b) (v : p ≤ q) :
    rat (weight b q * r).num = weight b q * r := by
  rw [← a.factor hb v,rat,map_mul]
  change _ * rat (weight b p * r).num = _
  rw [a.clear hb,weight_shift v,mul_assoc]

theorem finite.degree (a : finite b p r) (hb : Function.Injective b) (v : p ≤ q)
    (h : (weight b q * r).num ≠ 0) :
    ((weight b q * r).num.natDegree:ℤ) = (∑ j, q j) + r.intDegree := by
  have u : r ≠ 0 := by
    intro e
    simp [e] at h
  exact RatFunc.intDegree_polynomial.symm.trans
    ((congrArg RatFunc.intDegree (a.common hb v)).trans
      ((RatFunc.intDegree_mul (weight_ne _ _) u).trans
        (congrArg (· + r.intDegree) (weight_degree b q))))
end

section
/-! I, §7.1. Rational coefficients regular away from the four ends satisfy both versions of the cleared polynomial constraints, for signed degrees. -/
open EPI.Moment EPI.Moment.Rotation.Wide
variable {b : Fin 3 → K} {E : ℤ} {n : ℕ}
    {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ} {f : ℕ → RatFunc K}

def columns (b : Fin 3 → K) (P : Fin 3 → ℕ → ℤ) (n : ℕ)
    (f : ℕ → RatFunc K) (i : ℕ) : K[X] :=
  (weight b (fun j => P j (n-1)) * f i).num

structure Orders (n : ℕ) (b : Fin 3 → K) (E : ℤ) (P : Fin 3 → ℕ → ℤ) (R : ℕ → ℤ)
    (f : ℕ → RatFunc K) : Prop where
  finiteAt : ∀ i, i < n → finite b (fun j => P j i) (f i)
  infinity : ∀ i, i < n → f i ≠ 0 → (f i).intDegree ≤ E + R i

theorem Orders.bounds (h : Orders n b E P R f) (hb : Function.Injective b)
    (inc : ∀ j i k, i ≤ k → k < n → P j i ≤ P j k) :
    (∀ i, i < n → ∀ j, (X-C (b j))^(P j (n-1)-P j i).toNat ∣ columns b P n f i) ∧
    ∀ i, i < n → columns b P n f i ≠ 0 →
      ((columns b P n f i).natDegree:ℤ) ≤ E + Line.total P (n-1) + R i := by
  have q (i) (v : i < n) : (fun j => P j i) ≤ (fun j => P j (n-1)) :=
    fun j => inc j i (n-1) (by omega) (by omega)
  constructor
  · intro i v j
    rw [columns,← (h.finiteAt i v).factor hb (q i v)]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ j)) _
  intro i v z
  have y : f i ≠ 0 := by
    intro k
    simp [columns,k] at z
  rw [columns,(h.finiteAt i v).degree hb (q i v) z,Line.total]
  linarith only [h.infinity i v y]

theorem Orders.homogeneous {d m : ℕ} {t : EPI.Moment.Rotation.Model d m}
    (h : Orders t.a b E t.P t.R f) (hb : Function.Injective b) :
    EqualRay.PoleBounds t b E (columns b t.P t.a f) :=
  h.bounds hb t.increasing

theorem Orders.angular {t : Series} (h : Orders t.a b E t.P t.R f) (hb : Function.Injective b) :
    FourBounds t b E (columns b t.P t.a f) :=
  let v := h.bounds hb t.increasing
  ⟨v.1,v.2⟩
end

end
end EPI.FastChain.Pole
