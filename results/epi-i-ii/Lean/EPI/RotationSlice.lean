import EPI.RotationGrid

/-! Closed interval certificates for rotations. Both boundary checks use integers. Every intermediate parameter works, including ties and changes in the circular order. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

namespace Grid

def error (k : ℕ) : ℝ := 0.26*k-1.841

def ord (x j : ℕ) : ℕ := (x >>> (12*j)) % 64

def lift (x j : ℕ) : ℕ := (x >>> (12*j+6)) % 64

def line (k x j : ℕ) (w : ℝ) : ℝ := k*(w*ord x j-lift x j)-j

def scaled (k x j p : ℕ) : ℤ :=
  k*((p:ℤ)*ord x j-1000000*lift x j)-1000000*j

def fits (k x p : ℕ) (l : ℤ) (j : ℕ) :=
  decide (l ≤ scaled k x j p ∧ scaled k x j p ≤ l+(260*(k:ℤ)-1841)*1000)

def check (k a b x : ℕ) (l r : ℤ) :=
  (marks (ord x) k == 2^k-1) && scan (fun j => fits k x a l j && fits k x b r j) k

def Slice (k a b : ℕ) := ∀ w : ℝ, a ≤ 1000000*w → 1000000*w ≤ b → Spread k w (error k)

variable {k a b p x j d : ℕ} {l r : ℤ} {w : ℝ}

theorem fit (h : fits k x p l j = true) :
    (l:ℝ)/1000000 ≤ line k x j ((p:ℝ)/1000000) ∧
    line k x j ((p:ℝ)/1000000) ≤ (l:ℝ)/1000000+error k := by
  obtain ⟨v,t⟩ := of_decide_eq_true h
  have g := Int.cast_le (R:=ℝ) |>.mpr v
  have u := Int.cast_le (R:=ℝ) |>.mpr t
  unfold scaled at u g
  push_cast at u g
  unfold line error
  constructor <;> linarith only [u,g]

theorem join (h : Slice k a b) (g : Slice k b d) : Slice k a d := by
  intro w l r
  rcases le_total (1000000*w) (b:ℝ) with v|v
  · exact h w l v
  exact g w v r

theorem slice (h : check k a b x l r = true) : Slice k a b := by
  intro w wa wb
  obtain ⟨v,g⟩ := Bool.and_eq_true_iff.mp h
  have f (i : ℕ) (t : i < k) :=
    Bool.and_eq_true_iff.mp (scanned g t)
  have u (i j : ℕ) (s : i < k) (t : j < k) :
      line k x i w ≤ line k x j w + error k := by
    rcases le_total (ord x i) (ord x j) with e|e
    · have d := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg
        (sub_nonneg.mpr wa) (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr e)))
      have g := (fit (f i s).1).2
      have h := (fit (f j t).1).1
      unfold line at g h ⊢
      linarith only [d,g,h]
    have d := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg
      (sub_nonneg.mpr wb) (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr e)))
    have g := (fit (f i s).2).2
    have h := (fit (f j t).2).1
    unfold line at g h ⊢
    linarith only [d,g,h]
  have e := (permutation (beq_iff_eq.mp v)).1
  by_cases p : 0 < k
  · obtain ⟨j,j₁,j₂⟩ := exists_min_image (range k) (fun i => line k x i w) (nonempty_range_iff.mpr p.ne')
    exact ⟨ord x,lift x,line k x j w,e,fun i t =>
      ⟨j₂ i (mem_range.mpr t),u i j t (mem_range.mp j₁)⟩⟩
  exact ⟨ord x,lift x,0,e,fun i t => by omega⟩

end Grid

end
end EPI.Moment.Rotation
