import EPIPaperIIChordProjection
import EPIPaperIIChordCompactTransport

/-! The radial bound before and after rounding, and a smaller transport threshold for a known block. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]

section
/-! Exact criterion for the chordal projection to contract at the original scale. -/
theorem projection_iff {x y : ι → ℝ} (hx : 0 < radius x) (hy : 0 < radius y) :
    radius x * radius (unitOrder x - unitOrder y) ≤ radius (x-y) ↔
      (radius x - radius y) * (radius (x-y)^2 - radius x*(radius x-radius y)) ≤ 0 := by
  have h := radial hx hy
  rw [← sq_le_sq₀ (mul_nonneg hx.le (radius_nonneg _)) (radius_nonneg _),
    ← sub_nonpos]
  have e :
      ((radius x * radius (unitOrder x - unitOrder y))^2 - radius (x-y)^2) * radius y =
        (radius x - radius y) * (radius (x-y)^2 - radius x * (radius x-radius y)) := by
    rw [h]
    ring
  rw [← e]
  constructor
  · exact fun k => mul_nonpos_of_nonpos_of_nonneg k hy.le
  · exact fun k => le_of_not_gt fun u => (not_lt.mpr k) (mul_pos u hy)

theorem inward_contraction {x y : ι → ℝ} (hy : 0 < radius y)
    (u : 2 * radius (x-y)^2 ≤ radius x^2-radius y^2) :
    radius x * radius (unitOrder x-unitOrder y) ≤ radius (x-y) := by
  have l : radius y ≤ radius x := by
    apply le_of_sq_le_sq _ (radius_nonneg _)
    linarith only [u,sq_nonneg (radius (x-y))]
  apply (projection_iff (hy.trans_le l) hy).mpr
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l)
  nlinarith only [u, sq_nonneg (radius x-radius y)]
end

section
/-! One changed coordinate. The constant one holds as long as the old coordinate is at most three times the new one. -/
theorem one_coordinate {x y : α ⊕ Unit → ℝ}
    (h : headBlock x = headBlock y) (hy : 0 < radius y)
    (a : y (.inr ()) ≤ x (.inr ())) (b : x (.inr ()) ≤ 3 * y (.inr ()))
    (d : radius (x-y) = |y (.inr ()) - x (.inr ())|) :
    radius x * radius (unitOrder x-unitOrder y) ≤ radius (x-y) := by
  apply inward_contraction hy
  rw [d,sq_abs,outer_radius,outer_radius,h]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem rounding_contraction [Nonempty ι] (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {k j : ℕ} (hc : critical (jetLength n) k) (hj : j = k ∨ j = k+1) :
    let v := realOrders (Sum.elim m n)
    let z := realOrders (Sum.elim m (fun _ : Unit => j))
    radius v - 1 < radius z ∧
      radius v * radius (collapse (unitOrder v) - unitOrder z) ≤
        |(j:ℝ)-radius (realOrders n)| := by
  intro v z
  have hR : 0 < radius (collapse v) := by
    rw [collapse_radius]; exact orders_radius _ (positive_blocks m n hm hn)
  have hd : radius (collapse v - z) = |(j:ℝ)-radius (realOrders n)| := by
    have hz : z = shifted v (j:ℝ) := by funext i; cases i <;> rfl
    rw [hz]; exact shifted_radius v (j:ℝ)
  rw [normalized_collapse,← collapse_radius v,← hd]
  rcases le_or_gt (radius (collapse v)) (radius z) with h|h
  · exact ⟨by linarith,outward hR h⟩
  have hlt : (j:ℝ) < radius (realOrders n) := by
    have ht := (sq_lt_sq₀ (radius_nonneg _) hR.le).mpr h
    rw [outer_radius,outer_radius] at ht
    change radius (headBlock z)^2 + (j:ℝ)^2 <
      radius (headBlock z)^2 + radius (realOrders n)^2 at ht
    exact (sq_lt_sq₀ (Nat.cast_nonneg _) (radius_nonneg _)).mp (lt_of_add_lt_add_left ht)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hk := critical_positive (n := n) ⟨i, hn i⟩ hc
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hy : 1 ≤ radius z := hj'.trans ((le_abs_self _).trans (coord_bound z (.inr ())))
  have hu : radius (realOrders n) < j+1 := by
    have t : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
    linarith only [t,critical_left n hc]
  have hv : radius (collapse v - z) < 1 := by rw [hd,abs_lt]; constructor <;> linarith
  refine ⟨by linarith [(abs_lt.mp ((radius_sub _ _).trans_lt hv)).2],?_⟩
  refine one_coordinate rfl (by linarith) hlt.le ?_ hd
  change radius (realOrders n) ≤ 3 * (j:ℝ)
  linarith only [hu,hj']
end

section
/-! Two losses at a given integer block and the comparison to the compact cone constants. -/
def inwardLoss (x : ℝ) (k : ℕ) := max 0 (x-k)
def angularLoss (x : ℝ) (k : ℕ) := max (x-k) ((k:ℝ)+1-x)

theorem data_compare [Nonempty ι] {n : ι → ℕ} {k : ℕ} (hc : critical (jetLength n) k) :
    inwardLoss (radius (realOrders n)) k < 1 ∧
      angularLoss (radius (realOrders n)) k ≤ seamError ι := by
  have h := critical_left n hc
  refine ⟨max_lt zero_lt_one (by linarith only [h]),max_le ?_ ?_⟩
  · linarith only [h,seam_error_ge_one (ι := ι)]
  · linarith only [critical_right n hc]

theorem data_loss [Nonempty ι] (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {k j : ℕ} (hc : critical (jetLength n) k) (hj : j = k ∨ j = k+1) :
    let v := realOrders (Sum.elim m n)
    let z := realOrders (Sum.elim m (fun _ : Unit => j))
    let x := radius (realOrders n)
    radius v - inwardLoss x k ≤ radius z ∧
      radius v * radius (collapse (unitOrder v) - unitOrder z) ≤ angularLoss x k := by
  intro v z x
  have h₁ : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
  have h₂ : (j:ℝ) ≤ k+1 := by exact_mod_cast (show j ≤ k+1 by omega)
  have t : radius v^2 = radius (headBlock z)^2 + x^2 := by
    rw [← collapse_radius v,outer_radius]
    rfl
  have u : radius z^2 = radius (headBlock z)^2 + (j:ℝ)^2 := outer_radius z
  constructor
  · by_cases H : x ≤ j
    · have l : radius v ≤ radius z := by
        apply le_of_sq_le_sq _ (radius_nonneg _)
        rw [t,u]
        exact add_le_add_right (pow_le_pow_left₀ (radius_nonneg _) H 2) _
      exact (sub_le_self _ (le_max_left _ _)).trans l
    have b := (le_max_right 0 (x-(k:ℝ)))
    have hd : radius (collapse v - z) = |(j:ℝ)-x| := by
      have hz : z = shifted v (j:ℝ) := by funext i; cases i <;> rfl
      rw [hz]; exact shifted_radius v (j:ℝ)
    have c := (abs_le.mp (radius_sub (collapse v) z)).2
    rw [collapse_radius,hd,abs_of_neg (by linarith : (j:ℝ)-x < 0)] at c
    unfold inwardLoss
    linarith only [c,b,h₁]
  · refine (rounding_contraction m n hm hn hc hj).2.trans ?_
    change |(j:ℝ)-x| ≤ max (x-k) ((k:ℝ)+1-x)
    exact abs_le.mpr ⟨by linarith only [h₁,le_max_left (x-k) ((k:ℝ)+1-x)],
      by linarith only [h₂,le_max_right (x-k) ((k:ℝ)+1-x)]⟩
end

section
/-! Transport on a prescribed pair of adjacent twists with a data dependent cutoff. -/
variable {K : Type*} [Field K] [CharZero K]
variable [Nonempty ι]

def thresholdFor (x : ℝ) (k : ℕ) (Mr Ms a δ : ℝ) :=
  max (Ms/a) (max (Mr + inwardLoss x k) (angularLoss x k/δ))

theorem thresholdFor_le {n : ι → ℕ} {k : ℕ} (hk : critical (jetLength n) k)
    {Mr Ms a δ : ℝ} (hδ : 0 < δ) :
    thresholdFor (radius (realOrders n)) k Mr Ms a δ ≤ threshold ι Mr Ms a δ := by
  obtain ⟨f,g⟩ := data_compare hk
  exact max_le_max le_rfl (max_le_max (by linarith only [f])
    (div_le_div_of_nonneg_right g hδ.le))

theorem at_block (m : α → ℕ) (n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}
    {Mr Ms a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {k : ℕ} (hk : critical (jetLength n) k)
    (hr : thresholdFor (radius (realOrders n)) k Mr Ms a δ ≤ radius (realOrders (Sum.elim m n)))
    (hx : exactThroughout K X Mr) (hy : exactThroughout K Y Ms)
    (hw : a ≤ collapse (unitOrder (realOrders (Sum.elim m n))) (.inr ()))
    (hu : holdsTube X δ (collapse (unitOrder (realOrders (Sum.elim m n)))))
    (hb : peelBlock (unitOrder (realOrders (Sum.elim m n))) ∈ Y) :
    ∀ D : ℕ, genericExact K (Sum.elim m n) (D+1) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp := critical_positive (n := n) ⟨i,hn i⟩ hk
  have hR := orders_radius _ (positive_blocks m n hm hn)
  rw [normalized_peel hR] at hb
  obtain ⟨hS,hM,hδ'⟩ := show
      Ms / a ≤ _ ∧ Mr + inwardLoss (radius (realOrders n)) k ≤ _ ∧
        angularLoss (radius (realOrders n)) k / δ ≤ _ from
    ⟨(max_le_iff.mp hr).1,max_le_iff.mp (max_le_iff.mp hr).2⟩
  change a ≤ radius (tailBlock (unitOrder (realOrders (Sum.elim m n)))) at hw
  rw [normalized_block_size] at hw
  have hsize := (div_le_iff₀ ha).mp hS
  rw [mul_comm] at hsize
  have hm' := hy n hn (hsize.trans ((le_div_iff₀ hR).mp hw)) hb
  intro D
  have ho : ∀ j : ℕ, j = k ∨ j = k+1 →
      genericExact K (Sum.elim m (fun _ : Unit => j)) (D+1) := by
    intro j hj
    have hj' : 0 < j := by omega
    have p := positive_blocks m (fun _ : Unit => j) hm (fun _ => hj')
    obtain ⟨h,g⟩ := data_loss m n hm hn hk hj
    have hg := le_of_mul_le_mul_left (g.trans ((div_le_iff₀ hδ).mp hδ')) hR
    exact hx _ p ((show Mr ≤ radius (realOrders (Sum.elim m n)) -
          inwardLoss (radius (realOrders n)) k by linarith).trans h)
      (hu _ (normalize_positive (positive_orders _ p)) hg) D
  have hl := hm' (k-1)
  rw [Nat.sub_add_cancel hp] at hl
  exact generic_replacement m n D hk hl (hm' k) (ho k (.inl rfl)) (fun _ => ho _ (.inr rfl))
end

end
end BiranII.Chord
