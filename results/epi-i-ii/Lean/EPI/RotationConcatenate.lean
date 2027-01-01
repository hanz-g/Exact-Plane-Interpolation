import EPI.RotationNine

/-! All lengths, with no upper cutoff. At low angles take three blocks of ten and groups of five. At higher angles repeat twelve. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace ShortGrid

variable {w : ℝ}

theorem two_score (a : 0.399 ≤ w) (b : w ≤ 0.463) : Score w 2 (-740) :=
  two.score (by decide) (by push_cast; linarith) (by push_cast; linarith)

theorem tail_score (a : 0.399 ≤ w) (b : w ≤ 0.412) (k : ℕ) :
    Score w k (-740) := by
  have l : (↑(399000:ℕ):ℝ) ≤ 1000000*w := by push_cast; linarith
  have r : 1000000*w ≤ (↑(412000:ℕ):ℝ) := by push_cast; linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k 5 with h|h
    · interval_cases k
      · exact (Score.empty w).weaken (by decide)
      · exact Score.one w
      · exact two_score a (by linarith)
      · exact three.score (by decide) l r
      exact four.score (by decide) l r
    have g := (five.score (by decide) l r).add (ih (k-5) (by omega))
    rwa [Nat.add_sub_of_le h,zero_add] at g

theorem low_score (a : 0.399 ≤ w) (b : w ≤ 0.412) {k : ℕ} (p : 30 ≤ k) :
    Score w k 1060 := by
  have h : Score w 10 600 :=
    ten.score (by decide) (by push_cast; linarith) (by push_cast; linarith)
  have g := ((h.add h).add h).add (tail_score a b (k-30))
  rw [show 10+10+10+(k-30)=k by omega] at g
  exact g

theorem high_score (a : 0.412 ≤ w) (b : w ≤ 0.463) (k : ℕ) (p : 12 ≤ k) :
    Score w k 430 ∧ (16 ≤ k → Score w k 845) := by
  have l : (↑(412000:ℕ):ℝ) ≤ 1000000*w := by push_cast; linarith
  have r : 1000000*w ≤ (↑(463000:ℕ):ℝ) := by push_cast; linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k 16 with s|s
    · exact ⟨(short k p (by omega)).score (by omega) l r,fun x => False.elim (by omega)⟩
    suffices g : Score w k 845 from ⟨g.weaken (by decide),fun _ => g⟩
    rcases lt_or_ge k 21 with e|e
    · exact (full k s (by omega)).score (by omega) l r
    have u := last.score (by decide) l r
    rcases lt_or_ge k 24 with f|f
    · interval_cases k
      · exact u.weaken (by decide)
      · exact (u.add (Score.one w)).weaken (by decide)
      exact (u.add (two_score (by linarith) b)).weaken (by decide)
    have t := ((short 12 le_rfl (by decide)).score (by decide) l r).add
      (ih (k-12) (by omega) (by omega)).1
    rw [Nat.add_sub_of_le p] at t
    exact t.weaken (by decide)

theorem any_length (a : 0.399 ≤ w) (b : w ≤ 0.463) {k : ℕ} (p : 16 ≤ k)
    (h : 0.38+1/((k:ℝ)+1) ≤ w) : Score w k 845 := by
  rcases le_total w 0.412 with q|q
  · have x : 1 ≤ 0.032*((k:ℝ)+1) := (div_le_iff₀ (by positivity)).mp (by linarith)
    have v : (30:ℝ) ≤ k := by linarith
    exact (low_score a q (show 30 ≤ k by exact_mod_cast v)).weaken (by decide)
  exact (high_score q b k (by omega)).2 p

end ShortGrid

end
end EPI.Moment.Rotation
