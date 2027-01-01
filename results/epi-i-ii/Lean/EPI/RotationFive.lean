import EPI.RotationArc

/-! A short arc contains at most one of every five consecutive points. Partitioning a real interval into integer blocks keeps both endpoints exact. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

variable {c w : ℝ} {i j : ℤ} {s : Finset ℤ} {x y W : ℝ}

theorem small_gap (g : 0.399 ≤ w) (v : w ≤ 0.463) (p : i < j)
    (u : arc c w i ≤ 0.056) (l : arc c w j ≤ 0.056) : i+5 ≤ j := by
  let k := ⌊c+w*j⌋-⌊c+w*i⌋
  have a : arc c w j - arc c w i = w*((j-i:ℤ):ℝ)-k := by
    unfold arc Int.fract k
    push_cast
    ring
  have b : 0 ≤ arc c w i := Int.fract_nonneg _
  have d : 0 ≤ arc c w j := Int.fract_nonneg _
  by_contra! t
  have z : j-i = 1 ∨ j-i = 2 ∨ j-i = 3 ∨ j-i = 4 := by omega
  rcases z with h|h|h|h
  · rw [h,Int.cast_one] at a
    have e : (0:ℝ) < k ∧ (k:ℝ) < 1 := by constructor <;> linarith
    have : 0 < k ∧ k < 1 := by exact_mod_cast e
    omega
  · rw [h,Int.cast_ofNat] at a
    have e : (0:ℝ) < k ∧ (k:ℝ) < 1 := by constructor <;> linarith
    have : 0 < k ∧ k < 1 := by exact_mod_cast e
    omega
  · rw [h,Int.cast_ofNat] at a
    have e : (1:ℝ) < k ∧ (k:ℝ) < 2 := by constructor <;> linarith
    have : 1 < k ∧ k < 2 := by exact_mod_cast e
    omega
  · rw [h,Int.cast_ofNat] at a
    have e : (1:ℝ) < k ∧ (k:ℝ) < 2 := by constructor <;> linarith
    have : 1 < k ∧ k < 2 := by exact_mod_cast e
    omega

theorem Inside.sparse (h : Inside s x y) (p : 0 ≤ W) (q : y-x ≤ 5*W)
    (g : 0.399 ≤ w) (v : w ≤ 0.463) (t : ∀ i ∈ s, arc c w i ≤ 0.056) :
    (#s:ℤ) ≤ ⌈W⌉ := by
  have a : ⌈y⌉ ≤ ⌈x⌉+5*⌈W⌉ := by
    rw [Int.ceil_le]; push_cast
    linarith only [q,Int.le_ceil W,Int.le_ceil x]
  have b : #s ≤ #(Ico (0:ℤ) ⌈W⌉) := by
    apply card_le_card_of_injOn (fun i => (i-⌈x⌉)/5)
    · intro i m
      have := mem_Ico.mp (h.sub m)
      exact mem_Ico.mpr (by dsimp; omega)
    intro i m j n e
    dsimp at e
    rcases lt_trichotomy i j with l|l|l
    · have := small_gap g v l (t i m) (t j n)
      omega
    · exact l
    · have := small_gap g v l (t j n) (t i m)
      omega
  rw [Int.card_Ico] at b
  have := Int.ceil_nonneg p
  omega

end
end EPI.Moment.Rotation
