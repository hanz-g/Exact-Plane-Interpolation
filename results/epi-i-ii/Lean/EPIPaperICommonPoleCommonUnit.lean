import EPIPaperICommonPoleRationalColumns
import EPIPaperICommonFirstRankSpecialFiber

/-! I, §7.1. One and the same unit at the marked point for every column, also after adding the point. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Rational coefficients on the marked open, with signed powers of each end coordinate. -/
variable {A : Type u} [CommRing A] {φ : K[X] →+* A} {x y : A}

/-- Equality with the rational coefficient on an open where its denominator is invertible. -/
def Value (φ : K[X] →+* A) (r : RatFunc K) (x : A) : Prop :=
  ∃ p q : K[X], IsUnit (φ q) ∧ r * rat q = rat p ∧ x * φ q = φ p

theorem Value.mul (h : Value φ r x) (v : Value φ s y) : Value φ (r*s) (x*y) := by
  obtain ⟨p,q,k,a,b⟩ := h
  obtain ⟨f,g,l,c,d⟩ := v
  refine ⟨p*f,q*g,by rw [map_mul]; exact k.mul l,?_,?_⟩
  · unfold rat at *
    rw [map_mul,map_mul,mul_mul_mul_comm,a,c]
  rw [map_mul,map_mul,mul_mul_mul_comm,b,d]

theorem Value.polynomial {p : K[X]} (h : Value φ (rat p) x) : x = φ p := by
  obtain ⟨f,g,u,a,b⟩ := h
  have e : p*g = f := RatFunc.algebraMap_injective K
    ((map_mul (algebraMap K[X] (RatFunc K)) p g).trans a)
  apply u.mul_left_inj.mp
  rw [b,← map_mul,e]

theorem value_polynomial (φ : K[X] →+* A) (p : K[X]) : Value φ (rat p) (φ p) :=
  ⟨p,1,by simp,by simp [rat],by simp⟩

theorem value_power {p : K[X]} (hp : p ≠ 0) (h : IsUnit (φ p)) (n : ℤ) :
    ∃ u : Aˣ, Value φ (rat p ^ n) u := by
  cases n with
  | ofNat i =>
    obtain ⟨u,hu⟩ := h.pow i
    refine ⟨u,?_⟩
    rw [hu,Int.ofNat_eq_natCast,zpow_natCast,rat,← map_pow,← map_pow]
    exact value_polynomial _ _
  | negSucc i =>
    obtain ⟨u,hu⟩ := h.pow (i+1)
    refine ⟨u⁻¹,1,p^(i+1),by rw [map_pow];exact h.pow _,?_,?_⟩
    · unfold rat
      rw [zpow_negSucc,map_pow,inv_mul_cancel₀ (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hp)),
        map_one]
    rw [map_pow,← hu,Units.inv_mul,map_one]
end

section
/-! I, §7.1. On the open avoiding the three finite ends, passing to cleared polynomials is multiplication by one fixed unit, also after adding a point. -/
open EPI.Moment EPI.Moment.Rotation.Wide
variable {b : Fin 3 → K} {E : ℤ} {n : ℕ}
    {P : Fin 3 → ℕ → ℤ} {R : ℕ → ℤ} {f : ℕ → RatFunc K}
variable {A : Type u} [CommRing A] {φ : K[X] →+* A} {x y : A}

theorem value_weight (h : ∀ j, IsUnit (φ (X-C (b j)))) (p : Fin 3 → ℤ) :
    ∃ u : Aˣ, Value φ (weight b p) u := by
  choose u e using fun j => value_power (X_sub_C_ne_zero _) (h j) (p j)
  refine ⟨u 0 * u 1 * u 2,?_⟩
  rw [weight,Fin.prod_univ_three,Units.val_mul,Units.val_mul]
  exact ((e 0).mul (e 1)).mul (e 2)

/-- The same unit works for all sections, in all columns and for either scalar degree. -/
theorem common_unit (h : ∀ j, IsUnit (φ (X-C (b j)))) (hb : Function.Injective b)
    (inc : ∀ j i k, i ≤ k → k < n → P j i ≤ P j k) :
    ∃ u : Aˣ, ∀ (E : ℤ) (R : ℕ → ℤ) (f : ℕ → RatFunc K), Orders n b E P R f →
      ∀ i, i < n → ∀ x, Value φ (f i) x → x = (u:A) * φ (columns b P n f i) := by
  obtain ⟨u,v⟩ := value_weight h (fun j => P j (n-1))
  refine ⟨u⁻¹,?_⟩
  intro E R f z i e x y
  have l : (fun j => P j i) ≤ (fun j => P j (n-1)) :=
    fun j => inc j i (n-1) (by omega) (by omega)
  have w := v.mul y
  rw [← (z.finiteAt i e).common hb l] at w
  rw [columns,← w.polynomial,← mul_assoc,Units.inv_mul,one_mul]
end

end
end EPI.FastChain.Pole
