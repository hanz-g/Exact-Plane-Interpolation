import EPIEllipticMedian

/-! For floor rows the sign of the total surplus suffices. Neither upper bound in (5.1) is needed. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n i j : ℕ} {h x : ℤ} {m l : ℕ → ℤ}

def amount (n : ℕ) (m : ℕ → ℤ) := ∑ i ∈ range (n+1), m i

def pairRows (n : ℕ) (m : ℕ → ℤ) (i : ℕ) := m i + m (n-i)

theorem paired (n : ℕ) (m : ℕ → ℤ) : amount n (pairRows n m) = 2*amount n m := by
  have r := sum_range_reflect m (n+1)
  rw [Nat.add_sub_cancel] at r
  simp only [amount,pairRows,sum_add_distrib,r,two_mul]

theorem sum_rows {u : ℕ → ℤ} (p : ∀ i ≤ n, u i = h) :
    amount n u = (n+1:ℤ)*h := by
  rw [amount,sum_congr rfl (g:=fun _ => h)
    (fun i a => p i (Nat.lt_succ_iff.mp (mem_range.mp a)))]
  simp

theorem Balanced.sum (b : Balanced n h l) : 2*amount n l = (n+1:ℤ)*h :=
  (paired n l).symm.trans (sum_rows b.comp)

def Narrow (n : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, pairRows n m i ≤ pairRows n m j + 1

theorem Narrow.above (a : Narrow n m) (b : (n+1:ℤ)*h ≤ 2*amount n m) :
    ∀ i ≤ n, h ≤ pairRows n m i := by
  intro i t
  by_contra! v
  rw [← paired] at b
  have k : amount n (pairRows n m) < amount n (fun _ => h) :=
    sum_lt_sum (fun j r => by
      have := a j (Nat.lt_succ_iff.mp (mem_range.mp r)) i t
      omega) ⟨i,mem_range.mpr (by omega),v⟩
  rw [sum_rows (fun _ _ => rfl)] at k
  omega

theorem Narrow.below (a : Narrow n m) (b : 2*amount n m ≤ (n+1:ℤ)*h) :
    ∀ i ≤ n, pairRows n m i ≤ h := by
  intro i t
  by_contra! v
  rw [← paired] at b
  have k : amount n (fun _ => h) < amount n (pairRows n m) :=
    sum_lt_sum (fun j r => by
      have := a i t j (Nat.lt_succ_iff.mp (mem_range.mp r))
      omega) ⟨i,mem_range.mpr (by omega),v⟩
  rw [sum_rows (fun _ _ => rfl)] at k
  omega

end
end EPI.Elliptic
