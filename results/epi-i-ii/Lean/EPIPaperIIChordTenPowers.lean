import EPIPaperIIChordTenBlocks

/-! A stable box of integral systems for every power of ten. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! A one-unit reserve survives all simultaneous choices at the next level. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

def Box (B : ℝ) (x : ℕ) : Prop := |(x:ℝ)-B| ≤ 0.000424*B-1

theorem seam_ten : seamError (Fin 10) + 1 ≤ EPI.Tail.r := by
  unfold seamError
  rw [Fintype.card_fin]
  norm_num only [Nat.cast_ofNat]
  change (EPI.Tail.r+1)/2 + 1 ≤ EPI.Tail.r
  linarith [root_bounds.1]

theorem next_box
    (h : |radius (realOrders m) - EPI.Tail.r * B| ≤ EPI.Tail.r * (0.000424*B-1))
    {k j : ℕ} (hk : critical (jetLength m) k) (hj : j = k ∨ j = k+1) :
    Box (EPI.Tail.r * B) j := by
  unfold Box
  have g := critical_distance m hk j hj
  apply (abs_sub_le (j:ℝ) (radius (realOrders m)) (EPI.Tail.r * B)).trans
  linarith [seam_ten]

theorem box_radius (hB : 500213 ≤ B) (h : ∀ i, Box B (m i)) :
    |radius (realOrders m) - EPI.Tail.r * B| ≤ EPI.Tail.r * (0.000424*B-1) := by
  have hp : 0 ≤ 0.000424*B-1 := by linarith
  have q := radius_sub (realOrders m) (fun _ => B)
  rw [const_radius (by linarith : 0 ≤ B)] at q
  apply q.trans
  rw [← const_radius hp]
  apply le_of_sq_le_sq _ (radius_nonneg _)
  rw [radius_sq,radius_sq]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem next_base (hB : 500075 ≤ B) : 500213 ≤ EPI.Tail.r * B := by
  have g := mul_le_mul root_bounds.1.le hB (by norm_num) (by linarith [root_bounds.1])
  linarith
end

section
/-! Uniform boxes at every power of ten, for arbitrary integral orders. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

theorem power_step (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper)
    (a : ℕ) (hB : 500213 ≤ B)
    (n : Fin (10^a) → ℕ) (hn : ∀ i, Box B (n i)) : ExactAll n := by
  induction a generalizing B with
  | zero => exact one_mark (by simp)
  | succ a ih =>
    let e : (Σ _ : Fin (10^a), Fin 10) ≃ Fin (10^(a+1)) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_sigma,pow_succ])
    refine regroup e n ?_ ?_
    · intro i
      apply exact_block C E
      apply uniform_cap hB
      intro j
      exact le_trans (hn (e ⟨i,j⟩)) (by linarith)
    intro k j hk hj
    apply ih (next_base (B := B) (by linarith)) j
    exact fun i => next_box (box_radius hB (fun l => hn (e ⟨i,l⟩))) (hk i) (hj i)

theorem uniform_powers (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper)
    {a : ℕ} (hc : Fintype.card ι = 10^a)
    (hB : 500213 ≤ B) (n : ι → ℕ)
    (hn : ∀ i, |(n i:ℝ)-B| ≤ 0.000422*B) : ExactAll n := by
  let f : ι ≃ Fin (10^a) := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
  have h : ∀ i, Box B ((n ∘ f.symm) i) :=
    fun i => (hn (f.symm i)).trans (by linarith)
  have p := (power_step C E a hB _ h).rename f
  rwa [Function.comp_assoc,f.symm_comp_self,Function.comp_id] at p
end

end
end BiranII.Chord
