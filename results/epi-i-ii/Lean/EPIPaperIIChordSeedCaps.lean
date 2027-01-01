import EPIPaperIIChordBlockMass
import EPIPaperICommonCapAllDegrees

/-! The all-scale and large-scale ten-point caps from the interpolation input of Paper I. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! The mean threshold has a slightly better real norm cutoff by integrality. -/
open EPI.Directional EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds square)

theorem seed_mass (n : Fin 10 → ℕ) (hn : ∀ i, 0 < n i) {h : ℝ} (hd : angle n ≤ h) :
    radius (realOrders n) * (1-h^2/2) * EPI.Tail.r ≤ ((∑ i, n i : ℕ) : ℝ) := by
  have hp := orders_radius _ hn
  have hu := unit_order_norm _ hp
  have hg : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  have hi := pow_le_pow_left₀ (radius_nonneg _) hd 2
  rw [unit_diff hu equal_pos.2] at hi
  have he : (∑ i, unitOrder (realOrders n) i * equalUnit i) =
      (↑(∑ i, n i : ℕ) / radius (realOrders n)) / EPI.Tail.r := by
    rw [Nat.cast_sum,Finset.sum_div,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    change n i / radius (realOrders n) * (1 / EPI.Tail.r) = _
    rw [one_div,← div_eq_mul_inv]
  rw [he] at hi
  have hr := (le_div_iff₀ hg).mp (show 1-h^2/2 ≤
      (↑(∑ i, n i : ℕ) / radius (realOrders n)) / EPI.Tail.r by linarith)
  linarith [(le_div_iff₀ hp).mp hr]

theorem seed_mean (n : Fin 10 → ℕ) (hn : ∀ i, 0 < n i)
    (hN : 1581138.657 ≤ radius (realOrders n)) (hd : angle n ≤ 0.000425) :
    500000 ≤ average n := by
  have hi : (4999999:ℝ) < ↑(∑ i, n i : ℕ) := by
    apply lt_of_lt_of_le _ (seed_mass n hn hd)
    have ht := mul_le_mul hN root_bounds.1.le (by norm_num) (radius_nonneg _)
    linarith
  have hi' : 4999999 < ∑ i, n i := by exact_mod_cast hi
  have hh : (5000000:ℝ) ≤ ↑(∑ i, n i : ℕ) := by
    exact_mod_cast (show 5000000 ≤ ∑ i, n i by omega)
  rw [Nat.cast_sum] at hh
  unfold average
  linarith
end

section
/-! The two closed ten-point caps over any characteristic-zero field. -/
open EPI.Directional EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds square)

def seedCut : Row → ℝ
  | .all => 0
  | .large => 1581138.657

def center (α : Type*) : α → ℝ := fun _ => 1/EPI.Tail.r

theorem center_mem (h : Fintype.card α = 10) : center α ∈ positiveSphere _ := by
  let e : α ≃ Fin 10 := Fintype.equivOfCardEq (by rw [h,Fintype.card_fin])
  exact rename_sphere e equal_pos

theorem seed {j : Row} (C : MixedStrip j) (E : EPI.Ten.Nagata.StripUpper) :
    exactThroughout K (cap equalUnit j.rho) (seedCut j) := by
  intro n hn hN hm d
  apply Formula.over
  refine C.complete (EPI.Ten.Nagata.strip_iff_all.mp E) ⟨hn,hm.2,?_⟩ d
  intro he
  subst j
  exact Or.inl (seed_mean n hn hN hm.2)

theorem seed_at {j : Row} (C : MixedStrip j) (E : EPI.Ten.Nagata.StripUpper)
    (h : Fintype.card α = 10) :
    exactThroughout K (cap (center α) j.rho) (seedCut j) := by
  let e : α ≃ Fin 10 := Fintype.equivOfCardEq (by rw [h,Fintype.card_fin])
  have hv : center α = equalUnit ∘ e := rfl
  rw [hv]
  exact relabel (K := K) (t := j.rho) (N := seedCut j) e (v := equalUnit) (seed C E)
end

end
end BiranII.Chord
