import EPI.MomentSymbols

/-! Simultaneous dimension bounds for the normalized genus-two test. The upper direction does not require a separate vanishing of the column H¹. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

local instance (m : ℕ) : FiniteDimensional K (degreeLT K m) :=
  Module.Finite.equiv (degreeLTEquiv K m).symm

abbrev level (a : ℕ) (e : ℤ) (L : ℕ → ℤ) (q : ℕ → ℕ) :=
  capacity (a-1) e L (fun i => q i)

theorem source_size (K : Type*) [Field K] (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) :
    finrank K (Source K a e L R) = ∑ j ∈ range a, (e+1+L j+R j).toNat := by
  unfold Source
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [(degreeLTEquiv K _).finrank_eq,finrank_pi,Fintype.card_fin]

theorem target_size (K : Type*) [Field K] (a : ℕ) (q : ℕ → ℕ) :
    finrank K (Target K a q) = ∑ j ∈ range a, q j := by
  unfold Target
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  simp only [finrank_pi,Fintype.card_fin]

theorem source_target (K : Type*) [Field K] (a : ℕ) (e : ℤ)
    (L R : ℕ → ℤ) (q : ℕ → ℕ) :
    balance a R (level a e L q) ≤
      (finrank K (Source K a e L R):ℤ)-finrank K (Target K a q) := by
  rw [source_size,target_size,Nat.cast_sum,Nat.cast_sum,level,euler]
  exact sub_le_sub (sum_le_sum (fun _ _ => by omega)) le_rfl

variable [CharZero K]

theorem Chain.defects (g : Chain a L D) (R : ℕ → ℤ) (e : ℤ) (q : ℕ → ℕ) :
    finrank K (ker (jets a e L R D q)) ≤ excess a R (level a e L q) ∧
    finrank K (Target K a q ⧸ LinearMap.range (jets a e L R D q)) ≤
      shortage a R (level a e L q) :=
  EPI.Moment.defects (g.leading R e q) (source_target K ..)

theorem Chain.injective (g : Chain a L D) (r : Decreasing a R)
    (d : Dominates a R (level a e L q)) : Function.Injective (jets a e L R D q) :=
  lower (g.leading R e q) r d

theorem Chain.surjective (g : Chain a L D) (r : Decreasing a R)
    (d : Dominates a (level a e L q) R) : Function.Surjective (jets a e L R D q) :=
  upper (g.leading R e q) r d (source_target K ..)

end
end EPI.Moment.Line
