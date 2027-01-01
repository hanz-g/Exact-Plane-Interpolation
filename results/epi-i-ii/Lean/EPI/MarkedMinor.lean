import EPI.CriticalTests
import PartIIntegerHasseMinor

/-!
The integer matrix from the saved finite-interpolation certificates
is the specialization of the same universal matrix on the nose.
Selectors need not be separately certified as permutations.
-/
namespace EPIShared.ActualAtSitesMatrix
open PaperOneIntegerMinor BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] {n : ι → ℕ} {d r : ℕ}

theorem integral_specialization (z : ι → ℤ × ℤ) (n : ι → ℕ) (d : ℕ) :
    (universalMatrix ℤ n d).map (specialize (atIntegers K z)) =
      (integral z n d).map (Int.castRingHom K) := by
  rw [specialize_matrix]
  ext i j : 1
  rw [universalMatrix_eval_entry]
  simp only [integral,Matrix.map_apply,Int.coe_castRingHom,Int.cast_mul,
    cast_idigit,deltaJet,atIntegers]

theorem rank_of_integer_selection (z : ι → ℤ × ℤ)
    (rows : Fin r → Row n) (cols : Fin r → Column d)
    (h : (((integral z n d).submatrix rows cols).map (Int.castRingHom K)).det ≠ 0) :
    r ≤ finrank K (range (atSites n (atIntegers K z) d)) := by
  rw [← rank_specialize, integral_specialization]
  have hr := (Matrix.rank_of_det_ne_zero h).trans (Fintype.card_fin r)
  exact hr.ge.trans (Matrix.rank_submatrix_le ((integral z n d).map (Int.castRingHom K)) rows cols)

variable [Fintype ι]

theorem exact_of_integer_selection (z : ι → ℤ × ℤ)
    (rows : Fin r → Row n) (cols : Fin r → Column d)
    (hr : min (tri d) (jetLength n) ≤ r)
    (h : (((integral z n d).submatrix rows cols).map (Int.castRingHom K)).det ≠ 0) :
    planeExact n (atIntegers K z) d := by
  rw [planeExact_iff_rank,rank_specialize]
  exact hr.trans (rank_of_integer_selection z rows cols h)

theorem exact_of_modular_selection (L : Type*) [Field L] [CharZero L]
    (q : ℕ) [Fact q.Prime] (z : ι → ℤ × ℤ)
    (rows : Fin r → Row n) (cols : Fin r → Column d)
    (hr : min (tri d) (jetLength n) ≤ r)
    (h : (((integral z n d).submatrix rows cols).map (Int.castRingHom (ZMod q))).det ≠ 0) :
    planeExact n (atIntegers L z) d :=
  planeExact_atIntegers_of_reduction L
    (exact_of_integer_selection (K := ZMod q) z rows cols hr h)

end
end EPIShared.ActualAtSitesMatrix
