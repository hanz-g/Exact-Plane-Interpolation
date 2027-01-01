import EPI.JetRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Field.ZMod

/-!
Integral minor certificates for ordered affine marks. A certificate may be
found over a field of any characteristic. Only the same integral polynomial
is transported. There is no map from a finite field to a field of characteristic zero.
-/
namespace EPIShared.ActualAtSitesMatrix
open BiranII LinearMap Module MarkedRankOpen
noncomputable section
set_option autoImplicit false
universe v
variable {ι K : Type*} [Field K]

/-- A statement about polynomials over ℤ, independent of how they are tested. -/
def HasMinor (n : ι → ℕ) (d r : ℕ) : Prop :=
  ∃ (rows : Fin r ↪ Row n) (cols : Fin r ↪ Column d),
    ((universalMatrix ℤ n d).submatrix rows cols).det ≠ 0

/-- Coordinates of an integral ordered tuple in a chosen field. -/
def atIntegers (K : Type*) [Field K] (z : ι → ℤ × ℤ) : ι → K × K :=
  fun i => ((z i).1, (z i).2)

def integerEval (z : ι → ℤ × ℤ) : MvPolynomial (ι × Bool) ℤ →+* ℤ :=
  MvPolynomial.eval fun j => if j.2 then (z j.1).1 else (z j.1).2

theorem specialize_atIntegers (K : Type*) [Field K] (z : ι → ℤ × ℤ)
    (P : MvPolynomial (ι × Bool) ℤ) :
    specialize (atIntegers K z) P = (integerEval z P : K) := by
  have h : specialize (atIntegers K z) = (Int.castRingHom K).comp (integerEval z) := by
    ext i
    · simp [specialize, integerEval]
    · rcases i with ⟨i, b⟩
      cases b <;> simp [specialize, components, atIntegers, integerEval]
  exact DFunLike.congr_fun h P

theorem exists_integerEval_ne_zero {P : MvPolynomial (ι × Bool) ℤ} (hP : P ≠ 0) :
    ∃ z : ι → ℤ × ℤ, integerEval z P ≠ 0 := by
  by_contra! h
  apply hP
  apply MvPolynomial.funext
  intro x
  let z := fun i => (x (i, true), x (i, false))
  have e : integerEval z = MvPolynomial.eval x := by
    unfold integerEval
    congr 1
    funext j
    rcases j with ⟨i,b⟩
    cases b <;> rfl
  rw [← e, h, map_zero]

variable [Fintype ι]

theorem hasMinor_of_rank {n : ι → ℕ} {d r : ℕ} (p : ι → K × K)
    (h : r ≤ finrank K (range (atSites n p d))) : HasMinor n d r := by
  rw [← rank_specialize, le_rank_iff_minor] at h
  obtain ⟨rows, cols, hne⟩ := h
  exact ⟨rows, cols, fun hz => hne (by rw [hz, map_zero])⟩

/-- An integral reduction with the specified marks never increases rank. -/
theorem rank_atIntegers_le (L : Type*) [Field L] [CharZero L]
    (n : ι → ℕ) (z : ι → ℤ × ℤ) (d : ℕ) :
    finrank K (range (atSites n (atIntegers K z) d)) ≤
    finrank L (range (atSites n (atIntegers L z) d)) := by
  generalize he : finrank K (range (atSites n (atIntegers K z) d)) = r
  have hr := he.ge
  rw [← rank_specialize, le_rank_iff_minor] at hr ⊢
  obtain ⟨rows, cols, hne⟩ := hr
  refine ⟨rows, cols, ?_⟩
  rw [specialize_atIntegers] at hne ⊢
  intro hz
  have hzero := Int.cast_eq_zero.mp hz
  exact hne (by rw [hzero, Int.cast_zero])

theorem planeDim_atIntegers_le (L : Type*) [Field L] [CharZero L]
    (n : ι → ℕ) (z : ι → ℤ × ℤ) (d : ℕ) :
    planeDim n (atIntegers L z) d ≤ planeDim n (atIntegers K z) d := by
  have hk := rank_add_planeDim n (atIntegers K z) d
  have hl := rank_add_planeDim n (atIntegers L z) d
  rw [rank_specialize] at hk hl
  have := rank_atIntegers_le (K := K) L n z d
  omega

theorem planeExact_atIntegers_of_reduction (L : Type*) [Field L] [CharZero L]
    {n : ι → ℕ} {z : ι → ℤ × ℤ} {d : ℕ} (h : planeExact n (atIntegers K z) d) :
    planeExact n (atIntegers L z) d :=
  le_antisymm ((planeDim_atIntegers_le (K := K) L n z d).trans h.le)
    (space_lower n _ d)

private theorem separation_polynomial (ι : Type*) [Fintype ι] :
    ∃ P : MvPolynomial (ι × Bool) ℤ, P ≠ 0 ∧
      ∀ (L : Type v) [Field L] (p : ι → L × L),
        specialize p P ≠ 0 → Function.Injective p := by
  classical
  let S := Finset.univ.filter (fun a : ι × ι => a.1 ≠ a.2)
  let P : MvPolynomial (ι × Bool) ℤ :=
    ∏ a ∈ S, (MvPolynomial.X (a.1,true) - MvPolynomial.X (a.2,true))
  refine ⟨P, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact sub_ne_zero.mpr fun he => (Finset.mem_filter.mp ha).2
      (congrArg Prod.fst (MvPolynomial.X_injective he))
  · intro L _ p hp i j h
    by_contra hne
    apply hp
    unfold P
    rw [map_prod]
    apply Finset.prod_eq_zero (i := (i,j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
    rw [map_sub]
    simp [specialize, components, h]

/-- A finite family can start with different test configurations and different
residue characteristics. One integral ordered tuple then works for every test,
over every field away from the prime divisors of one nonzero integer. -/
theorem common_integer_witness {α : Type*} [Fintype α]
    (n : α → ι → ℕ) (d r : α → ℕ) (h : ∀ a, HasMinor (n a) (d a) (r a)) :
    ∃ (z : ι → ℤ × ℤ) (N : ℤ), N ≠ 0 ∧
      ∀ (L : Type v) [Field L], (N : L) ≠ 0 →
        Function.Injective (atIntegers L z) ∧
        ∀ a, r a ≤ finrank L (range (atSites (n a) (atIntegers L z) (d a))) := by
  classical
  choose rows cols hne using h
  let M := fun a => ((universalMatrix ℤ (n a) (d a)).submatrix (rows a) (cols a)).det
  obtain ⟨P, hp, distinct⟩ := separation_polynomial.{v} ι
  let Q := P * ∏ a, M a
  have hq : Q ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun a _ => hne a)
  obtain ⟨z,hz⟩ := exists_integerEval_ne_zero hq
  refine ⟨z, integerEval z Q, hz, ?_⟩
  intro L _ hL
  rw [← specialize_atIntegers] at hL
  change specialize _ (P * ∏ a, M a) ≠ 0 at hL
  rw [map_mul, map_prod] at hL
  refine ⟨distinct L _ (left_ne_zero_of_mul hL), fun a => ?_⟩
  rw [← rank_specialize, le_rank_iff_minor]
  exact ⟨rows a, cols a, Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hL) a
    (Finset.mem_univ a)⟩

end
end EPIShared.ActualAtSitesMatrix
