import EPIEllipticHalfTurn

/-! Exact minimum of each grouped Fourier column and all possible minimizing rows. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

structure Fundamental (n : ℕ) (N : ℤ) (l : ℕ → ℤ) (v : ℤ) (d : ℕ) : Prop where
  bound : d ≤ n
  parity : Even (v+N-d)
  lo : -l d < v
  hi : v ≤ l d

def Contributes (n : ℕ) (h N : ℤ) (l : ℕ → ℤ)
    (v : ℤ) (d : ℕ) (u : ℤ) (e j : ℕ) : Prop :=
  weight N l j = weight N l e ∧
  ((u = v ∧ e = d) ∨ (v = l d ∧ u = v-h ∧ e = n-d))

theorem Fundamental.minimum (g : Fundamental n N l v d) (b : Balanced n h l)
    (p : 2*N = n+h) (m : 0 < n) (o : Orbit n h v d u e)
    (y : j ≤ n) (z : j ≤ e) :
    Contributes n h N l v d u e j ∨ energy n h N l v d d < energy n h N l u e j := by
  have a := g.bound
  have lt := b.lt a
  have lo := g.lo
  have hi := g.hi
  have hn : (0:ℤ) < n := by omega
  rcases o with ⟨s,f⟩|⟨s,f⟩
  · rcases s.cost (by omega) (by omega) with rfl|x
    · rcases f.energy_cases (N:=N) b a y z m with ⟨rfl,w⟩|w
      · exact Or.inl ⟨w,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inr (add_lt_add_right (mul_lt_mul_of_pos_left w b.height) _)
    exact Or.inr (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left x hn)
      (mul_le_mul_of_nonneg_left (f.energy b a y z m N) b.height.le))
  · have f' : Fold n (↑(n-d:ℕ)) e := by rw [Nat.cast_sub a]; exact f
    have a' := Nat.sub_le n d
    rcases shift_odd_energy b p a m s lo hi with ⟨w,rfl⟩|x
    · rcases f'.energy_cases (N:=N) b a' y z m with ⟨rfl,i⟩|i
      · exact Or.inl ⟨i,Or.inr ⟨w,rfl,rfl⟩⟩
      · have t := turn_loss b p a v
        rw [← w,sub_self,mul_zero,add_zero] at t
        right
        rw [← t]
        exact add_lt_add_right (mul_lt_mul_of_pos_left i b.height) _
    right
    exact lt_of_lt_of_le x (add_le_add_right
      (mul_le_mul_of_nonneg_left (f'.energy b a' y z m N) b.height.le) _)

theorem Contributes.eq (c : Contributes n h N l v d u e j) (b : Balanced n h l)
    (p : 2*N = n+h) (a : d ≤ n) :
    energy n h N l u e j = energy n h N l v d d := by
  have t : energy n h N l u e j = energy n h N l u e e := by
    simp only [energy,fibreEnergy,c.1]
  rw [t]
  rcases c.2 with ⟨rfl,rfl⟩|⟨w,rfl,rfl⟩
  · rfl
  rw [turn_loss b p a,← w,sub_self,mul_zero,add_zero]

end
end EPI.Elliptic
