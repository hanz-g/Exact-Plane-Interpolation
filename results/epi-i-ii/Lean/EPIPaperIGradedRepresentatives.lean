import EPIPaperIWeightColon
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! The two algebraic lemmas of the original actual fast weighted
layer, separated from the choice of a line stalk. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false

theorem layer_representation {R : Type*} [CommRing R] (x t F : R)
    (q w : ℕ) (hq : 0 < q) (hf : F ∈ initialWeightIdeal x t q w) :
    ∃ c : Fin (w / q + 1) → R,
      F - (∑ h, c h * (x ^ h.val * t ^ (w - q * h.val))) ∈
        initialWeightIdeal x t q (w + 1) := by
  classical
  let J := initialWeightIdeal x t q (w + 1)
  let g : Fin (w / q + 1) → R := fun h => x ^ h.val * t ^ (w - q * h.val)
  let K : Ideal R := Ideal.span (Set.range g)
  have hle : initialWeightIdeal x t q w ≤ J ⊔ K := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, b, hab, rfl⟩
    by_cases he : q * a + b = w
    · have hmul : a * q ≤ w := by
        rw [Nat.mul_comm a q]
        omega
      have ha : a ≤ w / q := (Nat.le_div_iff_mul_le hq).mpr hmul
      let h : Fin (w / q + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
      have hb : w - q * a = b := by omega
      have hg : g h = x ^ a * t ^ b := by
        change x ^ a * t ^ (w - q * a) = x ^ a * t ^ b
        rw [hb]
      have hm : x ^ a * t ^ b ∈ K := Ideal.subset_span ⟨h, hg⟩
      exact Submodule.mem_sup_right hm
    · have hm : x ^ a * t ^ b ∈ J :=
        monomial_mem_initialWeightIdeal x t q (w + 1) a b (by omega)
      exact Submodule.mem_sup_left hm
  obtain ⟨r, hr, u, hu, hru⟩ := Submodule.mem_sup.mp (hle hf)
  have hu' : u ∈ Submodule.span R (Set.range g) := hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hu'
  have hc' : (∑ h, c h * (x ^ h.val * t ^ (w - q * h.val))) = u := hc
  refine ⟨c, ?_⟩
  rw [hc', ← hru, add_sub_cancel_right]
  exact hr

theorem layer_coefficients_descend {R : Type*} [CommRing R] (x t : R) (q w : ℕ)
    (hq : 0 < q) (c c' : Fin (w / q + 1) → R)
    (hc : ∀ h, Ideal.Quotient.mk (Ideal.span ({x,t} : Set R)) (c h) =
      Ideal.Quotient.mk (Ideal.span ({x,t} : Set R)) (c' h)) :
    (∑ h, c h * (x ^ h.val * t ^ (w - q * h.val))) -
      (∑ h, c' h * (x ^ h.val * t ^ (w - q * h.val))) ∈
      initialWeightIdeal x t q (w + 1) := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro h _
  have hh : h.val ≤ w / q := Nat.le_of_lt_succ h.isLt
  have hq' : q * h.val ≤ w := by
    rw [Nat.mul_comm q h.val]
    exact (Nat.le_div_iff_mul_le hq).mp hh
  have hw : q * h.val + (w - q * h.val) = w := Nat.add_sub_of_le hq'
  have hdiff : c h - c' h ∈ Ideal.span ({x,t} : Set R) := Ideal.Quotient.eq.mp (hc h)
  have hg := initial_monomial_coefficient_mod_curve
    (x := x) (t := t) (a := c h) (b := c' h) q h.val (w - q * h.val) hq hdiff
  rwa [hw] at hg

end
end EPI.Incidence.Coble.TwoWeights
