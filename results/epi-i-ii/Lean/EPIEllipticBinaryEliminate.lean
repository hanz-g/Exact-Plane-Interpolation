import EPIEllipticBinaryAllMoments

/-! Cancel one frequency at a time. No interpolation matrix is needed. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem eliminate_through [CharZero K] (N d : ℤ) (s : Finset ℤ) (a : d ∉ s)
    (u : ℤ → K) (p : ∀ i, i ≠ d → i ∉ s → u i = 0)
    (z : ∀ k : ℕ, k ≤ s.card → HasSum (fun i : ℤ => ((i+N:ℤ):K)^k * u i) 0) : u d = 0 := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    apply HasSum.unique _ (z 0 (Nat.zero_le _))
    apply (hasSum_ite_eq d (u d)).congr_fun
    intro i
    by_cases h : i = d
    · simp [h]
    simp [h,p i h]
  | @insert j s jm ih =>
    have hn : d ≠ j ∧ d ∉ s := by simpa using a
    have t := ih hn.2 (fun i => (((i+N:ℤ):K) - ((j+N:ℤ):K)) * u i)
    have e : (((d+N:ℤ):K) - ((j+N:ℤ):K)) * u d = 0 := by
      apply t
      · intro i l r
        by_cases b : i = j
        · simp [b]
        rw [p i l (by simp [b,r]),mul_zero]
      intro k t
      rw [Finset.card_insert_of_notMem jm] at z
      have h := (z (k+1) (by omega)).sub ((z k (by omega)).mul_left ((j+N:ℤ):K))
      rw [mul_zero,sub_zero] at h
      apply h.congr_fun
      intro i
      ring
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr fun w =>
      hn.1 (add_right_cancel (Int.cast_injective w)))


theorem eliminate [CharZero K] (N d : ℤ) (s : Finset ℤ) (a : d ∉ s)
    (u : ℤ → K) (p : ∀ i, i ≠ d → i ∉ s → u i = 0)
    (z : ∀ k : ℕ, HasSum (fun i : ℤ => ((i+N:ℤ):K)^k * u i) 0) : u d = 0 := eliminate_through N d s a u p (fun k _ => z k)

end
end EPI.Elliptic.Binary
