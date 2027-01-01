import Mathlib.FieldTheory.RatFunc.Degree

/-! I, §7.1. Signed pole bounds at the finite ends. Clear using the orders at all finite primes, over an arbitrary residue field. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Remove finite poles prime by prime. The ground field need not be algebraically closed. -/
abbrev rat (p : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) p

def regular (g : K[X]) (r : RatFunc K) := ¬ g ∣ r.denom

theorem regular.mul (h : Prime g) (a : regular g r) (b : regular g s) :
    regular g (r*s) :=
  fun t => (h.dvd_or_dvd (t.trans (RatFunc.denom_mul_dvd _ _))).elim a b

theorem of_polynomial (h : Prime g) (p : K[X]) : regular g (rat p) := by
  rw [regular,rat,RatFunc.denom_algebraMap]
  exact h.not_dvd_one

theorem regular_power (h : Prime g) {p : K[X]} (b : ¬ g ∣ p) (n : ℤ) :
    regular g (rat p ^ n) := by
  cases n with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,rat,← map_pow]
    exact of_polynomial h _
  | negSucc i =>
    rw [zpow_negSucc,rat,← map_pow,← one_div,← map_one (algebraMap K[X] (RatFunc K))]
    exact fun t => b (h.dvd_of_dvd_pow (t.trans (RatFunc.denom_div_dvd _ _)))

theorem everywhere (a : ∀ g, Prime g → regular g r) : rat r.num = r := by
  have h : IsUnit r.denom := by
    by_contra v
    obtain ⟨g,hg,d⟩ := WfDvdMonoid.exists_irreducible_factor v r.denom_ne_zero
    exact a g hg.prime d
  have q := r.num_div_denom
  rw [r.monic_denom.eq_one_of_isUnit h,map_one,div_one] at q
  exact q

theorem regular_product {ι : Type*} (S : Finset ι) (v : ι → RatFunc K)
    (h : Prime g) (a : ∀ i ∈ S, regular g (v i)) :
    regular g (∏ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    simpa only [rat,map_one] using of_polynomial h 1
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact regular.mul h (a _ (mem_insert_self _ _))
      (ih (fun k e => a k (mem_insert_of_mem e)))
end

section
/-! I, §7.1. Signed weights at the three finite ends, including negative and zero translated orders. No algebraic closure assumption. -/
variable {b : Fin 3 → K} {p q : Fin 3 → ℤ}

def weight (b : Fin 3 → K) (p : Fin 3 → ℤ) :=
  ∏ j, rat (X - C (b j)) ^ p j

def finite (b : Fin 3 → K) (p : Fin 3 → ℤ) (r : RatFunc K) : Prop :=
  (∀ g : K[X], Prime g → (∀ j, ¬ g ∣ X - C (b j)) → regular g r) ∧
  ∀ j, regular (X - C (b j)) (rat (X - C (b j)) ^ p j * r)

theorem finite.clear (a : finite b p r) (hb : Function.Injective b) :
    rat (weight b p * r).num = weight b p * r := by
  let F := fun (j : Fin 3) => rat (X - C (b j)) ^ p j
  refine everywhere (r:=weight b p * r) ?_
  intro g h
  by_cases v : ∀ j, ¬ g ∣ X - C (b j)
  · exact regular.mul h (regular_product univ F h (fun j _ => regular_power h (v j) (p j)))
      (a.1 _ h v)
  obtain ⟨j,t⟩ := not_forall.mp v
  replace t := not_not.mp t
  have d : X - C (b j) ∣ g := h.irreducible.dvd_symm (irreducible_X_sub_C (b j)) t
  have e : ∀ k ∈ univ.erase j, ¬ g ∣ X - C (b k) := by
    intro k hk z
    have h₀ := dvd_iff_isRoot.mp (d.trans z)
    simp only [IsRoot,eval_sub,eval_X,eval_C,sub_eq_zero] at h₀
    exact (mem_erase.mp hk).1 (hb h₀.symm)
  change regular g ((∏ i, F i) * r)
  rw [← prod_erase_mul univ F (mem_univ j),mul_assoc]
  have z : regular g (F j * r) := fun v => a.2 j (d.trans v)
  exact regular.mul h (regular_product (univ.erase j) F h
    (fun k hk => regular_power h (e k hk) (p k))) z

theorem weight_ne (b : Fin 3 → K) (p : Fin 3 → ℤ) : weight b p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _))

theorem weight_add (b : Fin 3 → K) (p q : Fin 3 → ℤ) :
    weight b (p+q) = weight b p * weight b q := by
  simp only [weight,Pi.add_apply,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => zpow_add₀ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero _)) _ _
end

end
end EPI.FastChain.Pole
