import EPI.TailConstants
import Mathlib.Tactic.Positivity

/-! Upper tails of real lists. Keep ties, count witnesses in dyadic intervals. -/

namespace BiranII.UpperTail
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {x w m : ι → ℝ} {C L D a t : ℝ}

section
/-! The upper-tail criterion for real lists, with ties counted in both sums. -/
def below (x : ι → ℝ) (i : ι) : Finset ι := {j | x j ≤ x i}

def bad (x : ι → ℝ) (C : ℝ) (i : ι) :=
  (∑ j ∈ below x i, x j^2) < C*x i^2

def tail (x : ι → ℝ) (t : ℝ) : Finset ι := {j | t ≤ x j}

def passes (x : ι → ℝ) (C : ℝ) :=
  ∀ t : ℝ, 0 < t → C * ((tail x t).filter (bad x C)).card ≤ ((tail x t).card : ℝ)

theorem in_below {i j : ι} : j ∈ below x i ↔ x j ≤ x i := by simp [below]

theorem in_tail {j : ι} : j ∈ tail x t ↔ t ≤ x j := by simp [tail]

theorem bad_sum {s : Finset ι} {i : ι} (hb : bad x C i)
    (hu : ∀ j ∈ s, x j ≤ x i) : ∑ j ∈ s, x j^2 < C*x i^2 := by
  have h : s ⊆ below x i := fun j hj => in_below.mpr (hu _ hj)
  exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans_lt hb

theorem count_low {s : Finset ι} {i : ι} (hb : bad x C i)
    (ha : 0 < a) (hl : ∀ j ∈ s, a ≤ x j) (hu : ∀ j ∈ s, x j ≤ x i) :
    (s.card:ℝ)*a^2 < C*x i^2 := by
  have h := sum_le_sum (s := s) (f := fun _ => a^2) (g := fun j => x j^2)
    (fun j hj => pow_le_pow_left₀ ha.le (hl j hj) 2)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans_lt (bad_sum hb hu)

theorem octave {s : Finset ι} (hc : 0 < C) (ha : 0 < a)
    (hl : ∀ j ∈ s, a ≤ x j) (hu : ∀ j ∈ s, x j < 2*a) (hb : ∀ j ∈ s, bad x C j) :
    (s.card:ℝ) ≤ 4*C := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨i,hi,he⟩ := exists_max_image s x h
  have hd : x i^2 ≤ (2*a)^2 := pow_le_pow_left₀ (ha.le.trans (hl i hi)) (hu i hi).le 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  linarith only [count_low (hb i hi) ha hl he,mul_le_mul_of_nonneg_left hd hc.le]
end

section
/-! Uniform multiplicity for a fixed witness by partition into dyadic half-open intervals. -/
omit [Fintype ι] in
theorem split_size (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    [∀ i, Decidable (¬p i)] :
    ((s.filter p).card:ℝ) + (s.filter (fun i => ¬p i)).card = s.card := by
  exact_mod_cast (card_filter_add_card_filter_not (s := s) p)

theorem dyadic {s : Finset ι} {k : ℕ} (hc : 0 < C) (ha : 0 < a)
    (hl : ∀ j ∈ s, a ≤ x j) (hu : ∀ j ∈ s, x j < 2^k*a) (hb : ∀ j ∈ s, bad x C j) :
    (s.card:ℝ) ≤ 4*C*k := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero,one_mul] at hu
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun i hi => (hu i hi).not_ge (hl i hi))
    simp [he]
  | succ k ih =>
    let p (j : ι) := x j < 2^k*a
    have h₁ := ih (s := s.filter p)
      (fun i hi => hl _ (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2)
      (fun i hi => hb _ (mem_filter.mp hi).1)
    have h₂ := octave (s := s.filter (fun i => ¬p i)) (x := x) hc
      (a := 2^k*a) (by positivity) (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
      (fun i hi => by
        have ht := hu _ (mem_filter.mp hi).1
        rw [pow_succ] at ht
        linarith)
      (fun i hi => hb _ (mem_filter.mp hi).1)
    rw [← split_size s p,Nat.cast_succ]
    linarith

theorem frequency {s : Finset ι} {k : ℕ} {j : ι}
    (hc : 0 < C) (hd : 0 < D) (hk : D ≤ 2^k)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ m i) (hu : ∀ i, m i ≤ D*w i)
    (hb : ∀ i ∈ s, bad m C i) :
    ((s.filter (fun i => w j ≤ w i ∧ m i < m j)).card:ℝ) ≤ 4*C*k := by
  have hp := (hw j).trans_le (hl j)
  apply dyadic (a := m j / D) (x := m) hc (by positivity)
  · intro i hi
    exact (div_le_iff₀ hd).mpr (by
      rw [mul_comm]
      exact (hu j).trans (mul_le_mul_of_nonneg_left
        ((mem_filter.mp hi).2.1.trans (hl i)) hd.le))
  · intro i hi
    refine (mem_filter.mp hi).2.2.trans_le ?_
    have hz : D*(m j/D) = m j := mul_div_cancel₀ _ hd.ne'
    exact hz.ge.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  intro i hi
  exact hb _ (mem_filter.mp hi).1
end

section
/-! Every actual deficient label either fails the reference test or has many larger witnesses. -/
theorem weigh_below {i : ι} {s : Finset ι} (hc : 0 < C)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w j ≤ m j) (hu : ∀ j, m j ≤ D*w j)
    (hb : bad m C i) (hs : ∀ j ∈ s, m j ≤ m i) :
    ∑ j ∈ s, w j^2 < C*D^2*w i^2 := by
  have h := sum_le_sum (s := s) (f := fun j => w j^2)
    (g := fun j => m j^2) (fun j _ => pow_le_pow_left₀ (hw j).le (hl j) 2)
  have hq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((hw i).trans_le (hl i)).le (hu i) 2) hc.le
  rw [mul_pow,← mul_assoc] at hq
  exact (h.trans_lt (bad_sum hb hs)).trans_le hq

theorem witnesses {i : ι} (hc : 0 < C)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w j ≤ m j) (hu : ∀ j, m j ≤ D*w j)
    (hb : bad m C i) (hg : ¬ bad w L i) (ht : t ≤ m i) :
    L-C*D^2 ≤ (((tail m t).filter (fun j => w j ≤ w i ∧ m i < m j)).card : ℝ) := by
  let s := (below w i).filter (fun j => m i < m j)
  have he := sum_filter_add_sum_filter_not (below w i) (fun j => m i < m j) (fun j => w j^2)
  have hz := weigh_below (s := (below w i).filter (fun j => ¬m i < m j))
    hc hw hl hu hb (fun _ hj => le_of_not_gt (mem_filter.mp hj).2)
  have hq := sum_le_card_nsmul s (fun j => w j^2) (w i^2) (fun j hj =>
    pow_le_pow_left₀ (hw j).le (in_below.mp (mem_filter.mp hj).1) 2)
  rw [nsmul_eq_mul] at hq
  have hs : s ⊆ (tail m t).filter (fun j => w j ≤ w i ∧ m i < m j) := by
    intro j hj
    obtain ⟨ha,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨in_tail.mpr (ht.trans hj'.le),in_below.mp ha,hj'⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hs))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (hw i))
  unfold bad at hg
  unfold s at hq ⊢
  linarith only [hg,he,hz,hq]

theorem reference_size {i : ι} (hc : 0 < C)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w j ≤ m j) (hu : ∀ j, m j ≤ D*w j)
    (hb : bad m C i) (ht : t ≤ m i) :
    ((tail w (w i)).card:ℝ) ≤ (tail m t).card+C*D^2 := by
  let s := tail w (w i)
  let p (j : ι) := t ≤ m j
  have hs : s.filter p ⊆ tail m t := fun j hj => in_tail.mpr (mem_filter.mp hj).2
  have hg : ((s.filter p).card:ℝ) ≤ (tail m t).card := Nat.cast_le.mpr (card_le_card hs)
  have hh : ((s.filter (fun j => ¬p j)).card:ℝ) ≤ C*D^2 := by
    let A := s.filter (fun j => ¬p j)
    have hz := weigh_below (s := A) hc hw hl hu hb (fun j hj =>
      (le_of_not_ge (mem_filter.mp hj).2).trans ht)
    have he := sum_le_sum (s := A) (f := fun _ => w i^2) (g := fun j => w j^2)
      (fun j hj => pow_le_pow_left₀ (hw i).le (in_tail.mp (mem_filter.mp hj).1) 2)
    rw [sum_const,nsmul_eq_mul] at he
    exact le_of_mul_le_mul_right (he.trans hz.le) (sq_pos_of_pos (hw i))
  exact (split_size s p).symm.le.trans (add_le_add hg hh)
end

end
end BiranII.UpperTail
