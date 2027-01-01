import EPI.MomentInterlace

/-! The count of unit gaps gives the upper kernel dimension, even when the dimension of the lower source exceeds its Euler index. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

theorem sum_gaps (a : ℕ) (R T : ℕ → ℤ) :
    (∑ i : Fin a, (ordered a T i - ordered a R i)) = -balance a R T := by
  rw [sum_sub_distrib,ordered_sum,ordered_sum,balance,sum_sub_distrib]
  ring

theorem shift_balance (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (q : ℕ → ℕ) :
    balance a R (level a (e+1) L q) = a+balance a R (level a e L q) := by
  unfold balance
  simp_rw [shift_level,show ∀ x y : ℤ, x-(y-1) = 1+(x-y) by intros; ring]
  rw [sum_add_distrib]
  simp

variable [CharZero K]

local instance (m : ℕ) : FiniteDimensional K (degreeLT K m) :=
  Module.Finite.equiv (degreeLTEquiv K m).symm

theorem Chain.upper_index (g : Chain a L D) (w : Nested a q) (r : Decreasing a R)
    (d : Dominates a (level a e L q) R) :
    (finrank K (ker (taylorJets a e L R D q)):ℤ) = balance a R (level a e L q) := by
  have u := (g.rank_bounds w e R).1
  have h := (taylorJets a e L R D q).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (g.upper w r d),finrank_top] at h
  have y := source_target K a e L R q
  have x := defect_identity a R (level a e L q)
  have := (shortage_zero r).mpr d
  omega

theorem Chain.gap_formula (g : Chain a L D) (w : Nested a q) (r : Decreasing a R)
    (b : Interlaces a R (level a e L q)) :
    (finrank K (ker (taylorJets a (e+1) L R D q)):ℤ) =
      a - ∑ i : Fin a, (ordered a (level a e L q) i - ordered a R i) := by
  have u := ((interlaces_iff (fun i _ => shift_level a e L q i)).mp b).2
  rw [g.upper_index w r u,shift_balance,sum_gaps,sub_neg_eq_add]

end
end EPI.Moment.Line
