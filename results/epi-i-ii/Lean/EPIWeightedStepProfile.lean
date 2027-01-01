import EPIWeightedFiberCoordinate

/-! The required infinitesimal direction for a whole profile is controlled by its largest single drop. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {p n : ℕ} {u v : ℕ → ℤ} {z : ℝ}

theorem Steps.sup (a : Steps p n u) (b : Steps p n v) :
    Steps p n (fun i => max (u i) (v i)) := by
  intro i h j l
  have := a i h j l
  have := b i h j l
  dsimp
  omega

theorem Steps.linear (p n : ℕ) (a : ℤ) : Steps p n (fun i => a-(p:ℤ)*i) := by
  intro i _ j _
  dsimp
  rcases le_total i j with h|h
  · rw [Nat.cast_sub h,mul_sub]
    omega
  have t : (p:ℤ)*j ≤ (p:ℤ)*i := by gcongr
  rw [Nat.sub_eq_zero_of_le h]
  simp only [Nat.cast_zero,mul_zero]
  omega

theorem floor_steps (a : ℤ) (o n : ℕ) (h : 0 ≤ z) (w : z ≤ p) :
    Steps p n (rows a z o) := by
  intro i _ j _
  have e : ((o:ℝ)+j)*z ≤ ((o:ℝ)+i)*z + ((p*(j-i):ℕ):ℝ) := by
    have d : (j:ℝ) ≤ i+((j-i:ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ i+(j-i))
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right d h,
      mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) (j-i))]
  have t := Int.floor_mono e
  rw [Int.floor_add_natCast,Nat.cast_mul] at t
  unfold rows
  omega

end
end EPI.Elliptic
