import EPIPaperIIChordTenPowers

/-! Recentering and collapsing a ten-point block with one exceptional entry. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! One exceptional coordinate in a ten-point block. Recenter by one tenth of its error. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

def SparseBlock (m : Fin 10 → ℕ) (B : ℝ) (i : Fin 10) : Prop :=
  |(m i:ℝ)-B| ≤ 0.0014*B ∧ ∀ j, j ≠ i → |(m j:ℝ)-B| ≤ 0.00001*B

theorem split_sum {u v : ℝ} (f : Fin 10 → ℝ) (i : Fin 10)
    (h : f i ≤ u) (l : ∀ j, j ≠ i → f j ≤ v) :
    ∑ j, f j ≤ u+9*v := by
  have ht := sum_le_sum (s := univ.erase i) (f := f) (g := fun _ => v)
    (fun j hj => l j (mem_erase.mp hj).1)
  rw [sum_erase_eq_sub (mem_univ i),sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  norm_num at ht
  linarith

variable {i : Fin 10}

theorem SparseBlock.mass (h : SparseBlock m B i) :
    0.999851*B ≤ average m := by
  have ht := split_sum (fun j => -(m j:ℝ)) i (u := -(0.9986*B)) (v := -(0.99999*B))
    (by linarith [(abs_le.mp h.1).1]) (fun j hj => by linarith [(abs_le.mp (h.2 j hj)).1])
  rw [sum_neg_distrib] at ht
  unfold average
  linarith

theorem SparseBlock.cap (h : SparseBlock m B i) (hB : 500075 ≤ B) : InCap .large m := by
  have hp (j : Fin 10) : 0 < m j := by
    apply (Nat.cast_pos (α := ℝ)).mp
    by_cases hj : j = i
    · subst j
      linarith [(abs_le.mp h.1).1]
    linarith [(abs_le.mp (h.2 j hj)).1]
  let c := B+((m i:ℝ)-B)/10
  have hc : |c-B| ≤ 0.00014*B := by
    dsimp [c]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h.1).1,(abs_le.mp h.1).2]
  have hm := h.mass
  refine deviation_cap (B := B) (c := c) hp (by linarith) (by linarith) (by linarith)
    (by linarith [(abs_le.mp hc).1]) ?_
  have he : |(m i:ℝ)-c| ≤ 0.00126*B := by
    dsimp [c]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h.1).1,(abs_le.mp h.1).2]
  have hl (j) (hj : j ≠ i) : |(m j:ℝ)-c| ≤ 0.00015*B := by
    have g := abs_sub_le (m j:ℝ) B c
    rw [abs_sub_comm B] at g
    linarith [h.2 j hj]
  refine le_trans (split_sum _ i (u := (0.00126*B)^2) (v := (0.00015*B)^2) ?_ ?_) ?_
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he _
  · intro j hj
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hl j hj) _
  linarith [sq_nonneg B]
end

section
/-! After one replacement the exceptional coordinate is absorbed in the ordinary box. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

variable {i : Fin 10}

theorem SparseBlock.upper (h : SparseBlock m B i) (hB : 0 ≤ B) :
    radius (realOrders m) ≤ EPI.Tail.r*(1.00015*B) := by
  have hp : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq,mul_pow,EPI.Tail.square]
  simp only [realOrders]
  refine le_trans (split_sum _ i (u := (1.0014*B)^2) (v := (1.00001*B)^2) ?_ ?_) ?_
  · apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    linarith [(abs_le.mp h.1).2]
  · intro j hj
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    linarith [(abs_le.mp (h.2 j hj)).2]
  linarith [sq_nonneg B]

theorem SparseBlock.radius_bound (h : SparseBlock m B i) (hB : 500075 ≤ B) :
    |radius (realOrders m)-EPI.Tail.r*B| ≤ EPI.Tail.r*(0.000424*B-1) := by
  have hp : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  have hl := (mul_le_mul_of_nonneg_left h.mass hp.le).trans (mass_lower m)
  have hv := h.upper (by linarith)
  have he := mul_le_mul_of_nonneg_left hB hp.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sparse_groups (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper)
    {a : ℕ} (e : (Σ _ : Fin (10^a), Fin 10) ≃ ι) (n : ι → ℕ)
    (hB : 500075 ≤ B) (h : ∀ i, ∃ l, SparseBlock (fun j => n (e ⟨i,j⟩)) B l) :
    ExactAll n := by
  refine regroup e n (fun i => exact_block C E ((h i).choose_spec.cap hB)) ?_
  intro k j hk hj
  exact power_step C E a (next_base hB) j
    (fun i => next_box ((h i).choose_spec.radius_bound hB) (hk i) (hj i))
end

end
end BiranII.Chord
