import EPI.RotationScore

/-! Allow different error budgets on short blocks. The same integer endpoint test bounds the full real interval. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
namespace ShortGrid
open Grid

def tolerance (k : ℕ) (s : ℤ) : ℝ := 0.26*k-(s:ℝ)/1000-1

def fits (k x p : ℕ) (s : ℤ) (l : ℤ) (j : ℕ) :=
  decide (l ≤ scaled k x j p ∧ scaled k x j p ≤ l+(260*(k:ℤ)-s-1000)*1000)

def check (k a b x : ℕ) (s l r : ℤ) :=
  (marks (ord x) k == 2^k-1) && scan (fun j => fits k x a s l j && fits k x b s r j) k

def Band (k a b : ℕ) (s : ℤ) := ∀ w : ℝ, a ≤ 1000000*w → 1000000*w ≤ b → Spread k w (tolerance k s)

variable {k a b p x j d : ℕ} {s l r : ℤ} {w : ℝ}

theorem fit (h : fits k x p s l j = true) :
    (l:ℝ)/1000000 ≤ line k x j ((p:ℝ)/1000000) ∧
    line k x j ((p:ℝ)/1000000) ≤ (l:ℝ)/1000000+tolerance k s := by
  obtain ⟨v,t⟩ := of_decide_eq_true h
  have g := Int.cast_le (R:=ℝ) |>.mpr v
  have u := Int.cast_le (R:=ℝ) |>.mpr t
  unfold scaled at u g
  push_cast at u g
  unfold line tolerance
  constructor <;> linarith only [u,g]

theorem join (h : Band k a b s) (g : Band k b d s) : Band k a d s := by
  intro w l r
  rcases le_total (1000000*w) (b:ℝ) with v|v
  · exact h w l v
  exact g w v r

theorem slice (h : check k a b x s l r = true) : Band k a b s := by
  intro w wa wb
  obtain ⟨v,g⟩ := Bool.and_eq_true_iff.mp h
  have f (i : ℕ) (t : i < k) :=
    Bool.and_eq_true_iff.mp (scanned g t)
  have u (i j : ℕ) (e₁ : i < k) (t : j < k) :
      line k x i w ≤ line k x j w + tolerance k s := by
    rcases le_total (ord x i) (ord x j) with e|e
    · have d := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg
        (sub_nonneg.mpr wa) (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr e)))
      have g := (fit (f i e₁).1).2
      have h := (fit (f j t).1).1
      unfold line at g h ⊢
      linarith only [d,g,h]
    have d := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg
      (sub_nonneg.mpr wb) (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr e)))
    have g := (fit (f i e₁).2).2
    have h := (fit (f j t).2).1
    unfold line at g h ⊢
    linarith only [d,g,h]
  have e := (permutation (beq_iff_eq.mp v)).1
  by_cases p : 0 < k
  · obtain ⟨j,j₁,j₂⟩ := exists_min_image (range k) (fun i => line k x i w) (nonempty_range_iff.mpr p.ne')
    exact ⟨ord x,lift x,line k x j w,e,fun i t =>
      ⟨j₂ i (mem_range.mpr t),u i j t (mem_range.mp j₁)⟩⟩
  exact ⟨ord x,lift x,0,e,fun i t => by omega⟩


theorem Band.score {z : ℝ} (p : Band k a b s) (h : 0 < k)
    (l : (a:ℝ) ≤ 1000000*z) (u : 1000000*z ≤ b) : Score z k s :=
  Score.spread h (p z l u)

end ShortGrid

end
end EPI.Moment.Rotation
