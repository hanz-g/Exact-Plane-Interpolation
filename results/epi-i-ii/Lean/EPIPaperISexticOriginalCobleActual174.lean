import EPIPaperISexticOriginalCobleCriticalStripFiniteTable
import EPI.FiveCertificate
import EPI.FirstRay

/-! The rank test for (174,55) on the actual Euler rectangle. Each of the five checks retains four opposite values and two order-one pair rows. The data include six short inverse columns. The columns of the matrix itself are recomputed inside Lean. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.Roster EPI.Roster.Five EPI.Hasse EPI.Packed
open EPI.CobleManuscriptArithmetic EPIShared.ActualAtSitesMatrix BiranII
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
universe u

private def fmt : Layout := ⟨24,10,8191⟩
private def rs : List ℕ := List.range 6
private def columns (j : ℕ) : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i => (List.range 10).map fun b => (i,b)).filter
    (fun a => (a.1+2*a.2)%5 == j)
private def rows (j : ℕ) : List ℕ :=
  (columns j).map (fun a => packed 2 1 0 (2^fmt.width) (chosen 1 1 rs) a.1 a.2)

private def inverseColumns : Fin 5 → List ℕ := ![
  [0x1db9c34d8c36883,0x3400d67a07b50b3,0xcac0528b9519b8d,0x189442061089f21,0xb90aba943242ad2,0x7b274188cce584],
  [0x7f1fab08ed7f1fa,0x2c0f12b39a2c0f1,0x7c3aed5f777c3ae,0x1aae535a531aae5,0xabe2a00000539d3,0x3a40d00000c53f0],
  [0x5081e742775081e,0xdc59d58680dc59d,0x5170b9176d5170b,0xbbc595a975bbc59,0xa24d7000005d326,0x2c38600000d3477],
  [0x832e3aa22e832e3,0x6a711b34506a711,0x62bfc5043262bfc,0xc4798797d0c479,0xf645200000093ab,0x44b0a00000bacf3],
  [0x18f5b2544018f5b,0x29e1c24f6029e1,0x85b45662c585b45,0x4ad67b58694ad67,0x400a00000fb7f3,0xac6fa0000053103]]

theorem original_174_minors (j : Fin 5) : Minor 2 9 1 1 0 j.val 6 := by
  refine certify fmt rs (rows j.val) (by decide) (by decide) ?_ (by decide) ?_
    (matches_of_compare (columns j.val) ?_) (covered_of_batch (inverseColumns j) ?_ ?_)
  all_goals fin_cases j <;> decide +kernel

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_rectangle_and_plane_174 :
    originalRectangleNullity K 174 55 = 0 ∧
    planeDim (fun _ : Fin 10 => 55) (universalGenericMarks K (ι := Fin 10)) 175 = 0 := by
  have hs : originalCriticalStripSquare 174 55 := by unfold originalCriticalStripSquare; decide
  have hr : 30 ≤ (reduced 2 9 1 1 0).rank := by
    have e := rank_lower (fun _ => 6) original_174_minors
    simpa using e
  have hz : originalRectangleNullity K 174 55 ≤ 0 :=
    (original_rectangle_nullity_le_reduced K 174 55).trans (Nat.sub_eq_zero_of_le hr).le
  exact ⟨Nat.eq_zero_of_le_zero hz,Nat.eq_zero_of_le_zero
    ((original_critical_strip_planeDim_le_rectangle K 174 55 hs).trans hz)⟩

theorem original_rectangle_and_plane_6663 :
    originalRectangleNullity K 6663 2107 = 0 ∧
    planeDim (fun _ : Fin 10 => 2107) (universalGenericMarks K (ι := Fin 10)) 6664 = 0 := by
  have hs : originalCriticalStripSquare 6663 2107 := by unfold originalCriticalStripSquare; decide
  have hz : originalRectangleNullity K 6663 2107 ≤ 0 :=
    (original_rectangle_nullity_le_reduced K 6663 2107).trans (Nat.sub_eq_zero_of_le single_rank.ge).le
  exact ⟨Nat.eq_zero_of_le_zero hz,Nat.eq_zero_of_le_zero
    ((original_critical_strip_planeDim_le_rectangle K 6663 2107 hs).trans hz)⟩

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
