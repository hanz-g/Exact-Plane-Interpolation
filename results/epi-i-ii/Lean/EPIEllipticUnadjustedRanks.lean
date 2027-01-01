import EPIEllipticJetTable

/-! Rank on the unadjusted jet conditions, with exact dimension of the remaining kernel. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open Module LinearMap
variable {S : Type*} [Field S] {a x : ℤ} {z : ℝ} {r : ℕ → ℤ}

theorem index_card (b : ∀ i ≤ n, 0 ≤ l i) : (Fintype.card (Index n l):ℤ) = amount n l := by
  rw [Fintype.card_sigma,Nat.cast_sum,amount,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_fin,len,Int.toNat_of_nonneg (b _ (Nat.le_of_lt_succ i.isLt))]

theorem table_injective (u : IsUnit (full n h N l L ξ).det)
    (w : ∀ i ≤ n, l i ≤ r i) (f : PowerSeries K →+* S) :
    finrank S (ker (table n h N l r L ξ f)) = 0 := by
  rw [ker_eq_bot.mpr (table_drop u w f)]
  simp

theorem table_kernel (u : IsUnit (full n h N l L ξ).det)
    (w : ∀ i ≤ n, r i ≤ l i) (a : ∀ i ≤ n, 0 ≤ r i) (f : PowerSeries K →+* S) :
    (finrank S (ker (table n h N l r L ξ f)):ℤ) = amount n l - amount n r := by
  have e := (table n h N l r L ξ f).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (table_add u w f),finrank_top,finrank_pi,finrank_pi] at e
  rw [← index_card a,← index_card (show ∀ i ≤ n, 0 ≤ l i from
    fun i t => (a i t).trans (w i t))]
  omega

end
end EPI.Elliptic
