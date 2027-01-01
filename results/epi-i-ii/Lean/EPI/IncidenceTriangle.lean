import EPI.IncidenceFinite

/-! Triangularity, diagonal products and the five actual swaps of the pivot order. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem lower_tri : lower.IsLowerTriangular := by
  have u : (allFin fun i => allFin fun j =>
      decide (j.val ≤ i.val) || eqb (lower i j) 0) = true := by decide +kernel
  intro i j h
  have v := all_ok (all_ok u i) j
  have w : ¬ j.val ≤ i.val := Nat.not_le.mpr h
  simp only [Bool.or_eq_true,decide_eq_true_eq,w,false_or] at v
  exact eqb_ok v

theorem upper_tri : upper.IsUpperTriangular := by
  have u : (allFin fun i => allFin fun j =>
      decide (i.val ≤ j.val) || eqb (upper i j) 0) = true := by decide +kernel
  intro i j h
  have v := all_ok (all_ok u i) j
  have w : ¬ i.val ≤ j.val := Nat.not_le.mpr h
  simp only [Bool.or_eq_true,decide_eq_true_eq,w,false_or] at v
  exact eqb_ok v

theorem lower_det : lower.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ lower_tri,← prod_eq]
  rfl

theorem upper_det : upper.det = entry 8 0 := by
  rw [Matrix.det_of_isUpperTriangular upper_tri,← prod_eq]
  rfl

theorem pivot : Equiv.Perm.sign perm = -1 := by
  simp only [perm,map_mul,Equiv.Perm.sign_swap' ]
  decide +kernel

end Marked

end
end EPI.Incidence
