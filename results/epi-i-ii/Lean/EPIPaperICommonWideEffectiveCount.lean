import EPI.RotationMidpoint

/-! A rotation bound for arbitrary lengths in the effective window of Section 8 -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u

section
/-! Two fixed partitions for all angular steps in the manuscript -/
def bands (m b : ℕ) (s : ℤ) : ℕ → List ℕ → Bool
  | a, [] => ok m a b s
  | a, x :: xs => ok m a x s && bands m b s x xs

theorem bands_spec {m a b : ℕ} {s : ℤ} {xs : List ℕ}
    (h : bands m b s a xs = true) : Band m a b s := by
  induction xs generalizing a with
  | nil => exact band h
  | cons i l ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    exact join (band p) (ih q)

def lowCheck (m : ℕ) := bands m 403333 (20*(m:ℤ)+(if m = 15 then 600 else -160))
  370000 [375000,388888,400000]

def highCheck (m : ℕ) := bands m 472223 (20*(m:ℤ)+500)
  403333 [407407,416666,421052,428571,434782,444444,450000,454545,461538,464285]

theorem lowBand {m : ℕ} (h : lowCheck m = true) :
    Band m 370000 403333 (20*(m:ℤ)+(if m = 15 then 600 else -160)) :=
  bands_spec (xs:=[375000,388888,400000]) h

theorem highBand {m : ℕ} (h : highCheck m = true) :
    Band m 403333 472223 (20*(m:ℤ)+500) :=
  bands_spec (xs:=[407407,416666,421052,428571,434782,444444,450000,454545,461538,464285]) h
end

section
/-! The bounds on both sides of the rotation cut hold at every block size from fifteen to twenty-nine -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem check_lengths {m : ℕ} (a : 15 ≤ m) (b : m ≤ 29) :
    lowCheck m = true ∧ highCheck m = true := by
  interval_cases m <;> decide +kernel
end

section
/-! Concatenation with a fifteen-term block handles arbitrary small positive sigma -/
theorem low_block {w : ℝ} (l : 0.37 ≤ w) (r : 1000000*w ≤ 403333) (m : ℕ)
    (h : 15 ≤ m) :
    Score w m (20*(m:ℤ)-160) ∧ (30 ≤ m → Score w m (20*(m:ℤ)+440)) := by
  have x : (↑(370000:ℕ):ℝ) ≤ 1000000*w := by push_cast; linarith
  have y : 1000000*w ≤ (↑(403333:ℕ):ℝ) := by simpa using r
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases b : m ≤ 29
    · have p := (lowBand (check_lengths h b).1).score (by omega) x y
      exact ⟨p.weaken (by split <;> omega),fun a => by omega⟩
    have j := (lowBand (check_lengths (m:=15) le_rfl (by decide)).1).score (by decide) x y
    have k := j.add (ih (m-15) (by omega) (by omega)).1
    rw [Nat.add_sub_of_le h] at k
    exact ⟨k.weaken (by omega),fun _ => k.weaken (by omega)⟩

theorem high_block {w : ℝ} (l : 403333 ≤ 1000000*w) (r : w ≤ 17/36)
    (m : ℕ) (h : 15 ≤ m) : Score w m (20*(m:ℤ)+500) := by
  have x : (↑(403333:ℕ):ℝ) ≤ 1000000*w := by simpa using l
  have y : 1000000*w ≤ (↑(472223:ℕ):ℝ) := by push_cast; linarith
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases b : m ≤ 29
    · exact (highBand (check_lengths h b).2).score (by omega) x y
    have j := (highBand (check_lengths (m:=15) le_rfl (by decide)).2).score (by decide) x y
    have k := j.add (ih (m-15) (by omega) (by omega))
    rw [Nat.add_sub_of_le h] at k
    exact k.weaken (by omega)
end

section
/-! The effective upper rotation bound on the whole closed slope range -/
theorem effective_rotation {m : ℕ} {w : ℝ} (a : 15 ≤ m)
    (l : 0.37 + 1 / ((m:ℝ)+1) ≤ w) (r : w ≤ 17/36) (c t : ℝ) (u : t ≤ 1) :
    m * (t - 0.24) + 0.44 ≤ (hits m c w t:ℝ) := by
  have p : Score w m (20*(m:ℤ)+440) := by
    rcases le_total 403333 (1000000*w) with h|h
    · exact (high_block h r m a).weaken (by omega)
    have v : 1 ≤ (w-0.37)*(m+1) := (div_le_iff₀ (by positivity)).mp (by linarith)
    have b : 30 ≤ m := by
      by_contra! k
      have y : (m:ℝ) ≤ 29 := by exact_mod_cast (show m ≤ 29 by omega)
      have z := mul_le_mul_of_nonneg_right (show w-0.37 ≤ (0.033333:ℝ) by linarith)
        (show (0:ℝ) ≤ m+1 by positivity)
      linarith
    exact (low_block (by linarith [show (0:ℝ) < 1 / ((m:ℝ)+1) by positivity]) h m a).2 b
  have z := p c t u
  push_cast at z
  linarith only [z]
end

end
end EPI.Moment.Rotation.Wide
