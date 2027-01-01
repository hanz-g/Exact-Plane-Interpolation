import BiranIISeam
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The single-seam implication of Paper II, Theorem A, with the two trace hypotheses made
explicit. -/
namespace BiranII
open Module LinearMap

def tri : ℕ → ℕ
  | 0 => 0
  | j+1 => tri j + j + 1

theorem tri_step (j : ℕ) : tri (j+1) = tri j + j + 1 := rfl

theorem tri_double (j : ℕ) : 2 * tri j = j * (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tri_step, Nat.mul_add, Nat.mul_add, ih]
    ring

theorem tri_formula (j : ℕ) : tri j = j * (j+1) / 2 := by
  rw [← tri_double, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [tri_step]; omega

def critical (T k : ℕ) : Prop := tri k ≤ T ∧ T < tri (k+1)

theorem critical_exists (T : ℕ) : ∃ k, critical T k := by
  induction T with
  | zero => exact ⟨0, le_rfl, Nat.zero_lt_succ 0⟩
  | succ T ih =>
    obtain ⟨k,l,u⟩ := ih
    by_cases h : T+1 < tri (k+1)
    · exact ⟨k, by exact ⟨by omega, h⟩⟩
    · refine ⟨k+1, by omega, ?_⟩
      rw [tri_step (k+1)]
      omega

theorem critical_unique {T k j : ℕ} (a : critical T k) (b : critical T j) : k = j := by
  rcases lt_trichotomy k j with l | l | l
  · exact False.elim (a.2.not_ge ((tri_mono (Nat.succ_le_of_lt l)).trans b.1))
  · exact l
  · exact False.elim (b.2.not_ge ((tri_mono (Nat.succ_le_of_lt l)).trans a.1))

theorem critical_remainder {T k : ℕ} (a : critical T k) :
    T = tri k + (T - tri k) ∧ T - tri k < k + 1 := by
  obtain ⟨l,u⟩ := a
  rw [tri_step] at u
  omega

def jetLength {ι : Type*} [Fintype ι] (n : ι → ℕ) : ℕ := ∑ i, tri (n i)

theorem critical_positive {ι : Type*} [Fintype ι] {n : ι → ℕ} {k : ℕ}
    (hn : ∃ i, 0 < n i) (hc : critical (jetLength n) k) : 0 < k := by
  obtain ⟨i,h⟩ := hn
  have a : tri 1 ≤ tri (n i) := tri_mono h
  have b : tri (n i) ≤ jetLength n :=
    Finset.single_le_sum (f := fun j => tri (n j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have c := hc.2
  by_contra! hz
  have e : k = 0 := by omega
  subst k
  exact c.not_ge (a.trans b)

variable {K V W S : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup S] [Module K S]
  [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K S]

/-- Adjacent tests without a redundant second test in the exact-length case. -/
theorem adjacent_seam (r : V →ₗ[K] S) (s : W →ₗ[K] S)
    {T k : ℕ} {χ : ℤ} (hc : critical T k) (hs : finrank K S = k+1)
    (hi : finrank K (ker s) = 0)
    (hb : (finrank K W : ℤ) = (tri (k+1) : ℤ) - T)
    (ho : (finrank K V : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < T → (finrank K (ker r) : ℤ) = max (χ - tri (k+1)) 0)
    (ht : tri k < T → transverse (range r) (range s)) :
    (finrank K (seam r s) : ℤ) = max (χ - T) 0 := by
  have step := tri_step k
  rcases lt_or_eq_of_le hc.1 with h | h
  · have u := hc.2
    have e := seam_defect r s ((T : ℤ) - tri k) 0 (by omega) (ht h)
    have y := ho' h
    omega
  · rw [seam_full_inner r s (by omega) hi, ho, h]

/-- Prop. 2.2 after identifying the special kernel and the common Euler characteristic.
    The upper bound and Euler identity remain separate geometric obligations. -/
theorem transfer_euler {g h₁ b : ℕ} {χ : ℤ} (hUpper : g ≤ b)
    (hEuler : (g : ℤ) - h₁ = χ) (hCentral : (b : ℤ) = max χ 0) :
    (g : ℤ) = max χ 0 := by omega

theorem adjacent_transfer (r : V →ₗ[K] S) (s : W →ₗ[K] S)
    {T k g h₁ : ℕ} {χ : ℤ} (hc : critical T k) (hs : finrank K S = k+1)
    (hi : finrank K (ker s) = 0)
    (hb : (finrank K W : ℤ) = (tri (k+1) : ℤ) - T)
    (ho : (finrank K V : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < T → (finrank K (ker r) : ℤ) = max (χ - tri (k+1)) 0)
    (ht : tri k < T → transverse (range r) (range s))
    (hUpper : g ≤ finrank K (seam r s))
    (hEuler : (g : ℤ) - h₁ = χ - T) :
    (g : ℤ) = max (χ - T) 0 :=
  transfer_euler hUpper hEuler (adjacent_seam r s hc hs hi hb ho ho' ht)

end BiranII
