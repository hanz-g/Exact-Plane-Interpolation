import EPI.CapSorted

/-! The remaining numerical clause of Paper II, Corollary 11.5. For 35 entries, the supporting
vector which is 1 on the 32 quartet entries and 0 on the three singletons gives S-U≤√32. Since
S>√34 and the cost B contains U, S+B>2√34-√32>6. This is the same cap Cauchy–Schwarz argument,
with exact rational square certificates. No assertion κ>0 for N=36. The already verified cap
degree margin and height are retained for every N≥35, using the actual consecutive sorted
grouping. -/
namespace BiranII.OriginalSortedCapThirtyFiveNumerical
open EPI.Quartet.Cluster EPI.Quartet.Asymptotic EPI.Quartet.Asymptotic.Cap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem original_cap_kappa_pos_thirty_five
    {x : Input (Fin 3) (Fin 8)} (h : Inside x) :
    0 < kappa (transform x) := by
  let w : Labels (Fin 3) (Fin 8) → ℝ :=
    Sum.elim (fun _ => 0) (fun _ => 1)
  have hw : countSq w = 32 := by
    norm_num [countSq,w,Labels,Fintype.sum_sum_type,Fintype.card_prod]
  have hW := support h w
  rw [hw] at hW
  have hW' : (∑ b : Fin 8 × Fin 4, x (.inr b)) ≤ Real.sqrt 32 := by
    change (∑ i : Fin 3 ⊕ (Fin 8 × Fin 4), w i * x i) ≤ Real.sqrt 32 at hW
    rw [Fintype.sum_sum_type] at hW
    simpa [w] using hW
  have hCard : Fintype.card (Labels (Fin 3) (Fin 8)) = 35 := by
    norm_num [Labels]
  have hS := h.high
  rw [hCard] at hS
  have hS' : Real.sqrt 34 < ∑ i, x i := by
    norm_num at hS
    rw [Fintype.sum_sum_type]
    exact hS
  have hSum : (∑ i, x i) =
      (∑ j : Fin 3, x (.inl j)) + ∑ b : Fin 8 × Fin 4, x (.inr b) :=
    Fintype.sum_sum_type x
  have hB : (∑ j : Fin 3, x (.inl j)) ≤ cost (transform x) := by
    have hSpread : 0 ≤ ∑ i : Fin 8, spread (transform x) i :=
      Finset.sum_nonneg fun i _ => spread_nonneg x i
    unfold cost
    have he (j : Fin 3) : transform x (.inl j) = x (.inl j) := rfl
    simp only [he]
    linarith only [hSpread]
  have h34 : (583 : ℝ)/100 < Real.sqrt 34 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h32 : Real.sqrt 32 < (566 : ℝ)/100 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hSix : 6 < (∑ i, x i) + cost (transform x) := by
    linarith only [hW',hS',hSum,hB,h34,h32]
  unfold kappa
  linarith only [total_order x,hSix]

theorem original_sorted_cap_numerical {N : ℕ} (y : Fin N → ℝ)
    (hN : 35 ≤ N) (hSq : ∑ i, y i^2 = 1)
    (hSum : Real.sqrt ((N : ℝ)-1) < ∑ i, y i) :
    let z := transform (y ∘ arrange y)
    (∀ i, 0 < y i) ∧ (∀ i, 0 < excess z i) ∧ cost z < 1 ∧
      kappa z+2 < ∑ i, excess z i ∧
      ((N = 35 ∨ 37 ≤ N) → 0 < kappa z) := by
  have h : Inside y := ⟨hSq,by simpa using hSum⟩
  have hx := inside_rename (arrange y) h
  have hR : Fintype.card (Fin (N%4)) ≤ 3 := by simp; omega
  have hCard : Fintype.card (Grouping N) = N := by
    rw [Fintype.card_congr (arrange y),Fintype.card_fin]
  have hNN : 35 ≤ Fintype.card (Grouping N) := by
    rw [hCard]
    exact hN
  have hD := degree_condition hx (arranged y) hR hNN
  refine ⟨positive h,hD.positive,cost_lt hx (arranged y) hR hNN,hD.margin,?_⟩
  intro hn
  rcases hn with h35|h37
  · subst N
    exact original_cap_kappa_pos_thirty_five hx
  · have hn' : 37 ≤ Fintype.card (Grouping N) := by
      rw [hCard]
      exact h37
    exact kappa_pos hx hn'

end
end BiranII.OriginalSortedCapThirtyFiveNumerical
