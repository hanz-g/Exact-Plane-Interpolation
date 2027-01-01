import EPIEllipticShortRuns

/-! The two cosets in a Fourier orbit, after grouping opposite fiber frequencies. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

def Shift (b x y : ℤ) : Prop := ∃ k : ℤ, y = x + 2*b*k

def Fold (b x y : ℤ) : Prop := Shift b x y ∨ Shift b (-x) y

def Orbit (n : ℕ) (h v : ℤ) (d : ℕ) (u : ℤ) (e : ℕ) : Prop :=
  (Shift h v u ∧ Fold n d e) ∨ (Shift h (v-h) u ∧ Fold n (↑n-d) e)

theorem Shift.refl (h v : ℤ) : Shift h v v := ⟨0,by ring⟩

theorem Orbit.refl (n : ℕ) (h v : ℤ) (d : ℕ) : Orbit n h v d v d :=
  Or.inl ⟨Shift.refl _ _,Or.inl (Shift.refl _ _)⟩

theorem Orbit.next (h v : ℤ) (a : d ≤ n) : Orbit n h v d (v-h) (n-d) :=
  Or.inr ⟨Shift.refl _ _,Or.inl (by rw [Nat.cast_sub a]; exact Shift.refl _ _)⟩

theorem Shift.trichotomy (b : 0 ≤ h) (s : Shift h v u) :
    u = v ∨ u ≤ v-2*h ∨ v+2*h ≤ u := by
  obtain ⟨t,rfl⟩ := s
  rcases lt_trichotomy t 0 with a|rfl|a
  · exact Or.inr (Or.inl (by nlinarith))
  · simp
  · exact Or.inr (Or.inr (by nlinarith))

theorem Fold.gap (a : d ≤ n) (f : Fold n d e) :
    e = d ∨ (d < e ∧ 2*n-d ≤ e) := by
  rcases f with s|s <;> have := s.trichotomy (by omega) <;> omega

theorem Shift.cost (a : -h < v) (b : v < h) (s : Shift h v u) :
    u = v ∨ v^2 < u^2 := by
  rcases s.trichotomy (by omega) with r|r|r
  · exact Or.inl r
  · right
    nlinarith [mul_pos (show 0 < v-u by omega) (show 0 < -v-u by omega)]
  · right
    nlinarith [mul_pos (show 0 < u-v by omega) (show 0 < u+v by omega)]

theorem Shift.odd (s : Shift h (v-h) u) (b : 0 ≤ h) : u ≤ v-h ∨ v+h ≤ u := by
  have := s.trichotomy b
  omega

end
end EPI.Elliptic
