import EPI.TailDefinitions

/-! A single complementary profile with no consecutive drops, for both I §5.2 and §10.2. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

def mid (u v w : ℤ) := max (min u v) (min (max u v) w)

theorem mid_mono {u v w x y z : ℤ} (a : u ≤ x) (b : v ≤ y) (c : w ≤ z) :
    mid u v w ≤ mid x y z :=
  max_le_max (min_le_min a b) (min_le_min (max_le_max a b) c)

theorem mid_shift (u v w k : ℤ) : mid (u+k) (v+k) (w+k) = mid u v w + k := by
  simp only [mid,max_add_add_right,min_add_add_right]

theorem mid_between (u v w : ℤ) : min u v ≤ mid u v w ∧ mid u v w ≤ max u v :=
  ⟨le_max_left _ _, max_le ((min_le_left u v).trans (le_max_left _ _)) (min_le_left _ _)⟩

theorem mid_complement (u v w h : ℤ) :
    mid u v w + mid (h-v) (h-u) (h-w) = h := by
  unfold mid
  omega

def flat (n : ℕ) (h : ℤ) (i : ℕ) := if 2*i ≤ n then (h+1)/2 else h/2

def adjust (n : ℕ) (h : ℤ) (m : ℕ → ℤ) (i : ℕ) :=
  mid (m i) (h-m (n-i)) (flat n h i)

def Gentle (n : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ n → j ≤ i+2 → m j ≤ m i ∧ m i ≤ m j+1

structure Balanced (n : ℕ) (h : ℤ) (l : ℕ → ℤ) : Prop where
  positive : ∀ i ≤ n, 0 < l i
  comp : ∀ i ≤ n, l i + l (n-i) = h
  gentle : Gentle n l

variable {n i j : ℕ} {h x : ℤ} {m l : ℕ → ℤ}

theorem adjust_gentle (a : Gentle n m) (h : ℤ) : Gentle n (adjust n h m) := by
  intro i j u v t
  obtain ⟨b,c⟩ := a u v t
  obtain ⟨d,e⟩ := a (show n-j ≤ n-i by omega) (by omega) (by omega)
  have f : flat n h j ≤ flat n h i ∧ flat n h i ≤ flat n h j + 1 := by
    unfold flat; split_ifs <;> omega
  unfold adjust
  rw [← mid_shift]
  exact ⟨mid_mono b (by omega) f.1,mid_mono c (by omega) f.2⟩

theorem balance (a : Gentle n m) (b : ∀ i ≤ n, 0 < m i)
    (p : h = (n:ℤ) - 2*x) (q : 2 ≤ h) : Balanced n h (adjust n h m) := by
  refine ⟨?_,?_,adjust_gentle a _⟩
  · intro i t
    have z : 0 < flat n h i := by unfold flat; split <;> omega
    exact lt_of_lt_of_le (lt_min (lt_max_of_lt_left (b i t)) z) (le_max_right _ _)
  · intro i t
    have z : flat n h (n-i) = h - flat n h i := by unfold flat; split_ifs <;> omega
    unfold adjust
    rw [Nat.sub_sub_self t,z]
    simpa only [sub_sub_cancel] using mid_complement (m i) (h-m (n-i)) (flat n h i) h

end
end EPI.Elliptic
