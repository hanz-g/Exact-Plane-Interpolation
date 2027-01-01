import EPIPaperISexticOriginalCobleActualRectangleKernel
import EPIPaperISexticOriginalCobleFiveRectangleNullity

/-! The actual critical-strip rectangle, the integral arithmetic roster
    and its residue at 1021. The example at (13326,4214) uses the five
    existing kernel-checked rank certificates with no rank premise. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.CobleManuscriptArithmetic EPI.ProductTwistCoefficientBox
open EPI.Roster EPI.Roster.Rect EPIShared.ActualAtSitesMatrix BiranII Module
open EPI.CobleOriginalPlaneExactSquareEvaluation
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_critical_strip_parameters (d m : ℕ) (hs : originalCriticalStripSquare d m) :
    p d m = (EPI.Sextic.p d m).toNat ∧
    u d m = EPI.Sextic.u d m ∧
    varpi d = (EPI.Sextic.remainder d m).toNat ∧
    min (h d m) (t d m / 2) = limit d m := by
  have st : EPI.Sextic.Strip d m :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast hs.1, hs.2⟩
  obtain ⟨_,_,_,_,_,_,hp,hw,_⟩ := EPI.Sextic.divisions (d := d) (m := m)
  have hn : 0 ≤ EPI.Sextic.h d m := by
    unfold EPI.Sextic.h EPI.Sextic.s
    have := st.r_pos
    omega
  have ht : 0 ≤ EPI.Sextic.t d m := add_nonneg st.x_nonneg hn
  refine ⟨congrArg Int.toNat hp,?_,?_,?_⟩
  · change 2*((EPI.Sextic.h d m).toNat : ℤ) - ((EPI.Sextic.t d m).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hn,Int.toNat_of_nonneg ht]
    exact (EPI.Sextic.parameters (d := d) (m := m)).2.1.symm
  · rw [← hw]
    unfold varpi
    omega
  · change min (EPI.Sextic.h d m).toNat ((EPI.Sextic.t d m).toNat / 2) =
      (min (EPI.Sextic.h d m) (EPI.Sextic.t d m / 2)).toNat
    omega

theorem original_rectangle_nullity_eq_standard (d m : ℕ) (hs : originalCriticalStripSquare d m) :
    originalRectangleNullity K d m = finrank K (standard K d m) := by
  obtain ⟨hp,hu,hw,hL⟩ := original_critical_strip_parameters d m hs
  unfold originalRectangleNullity
  rw [original_roster_rectangle_nullity, hp,hu,hw,hL]
  rfl

theorem original_rectangle_nullity_le_reduced (d m : ℕ) :
    originalRectangleNullity K d m ≤
      (h d m+1)*(p d m+1) -
        (Five.reduced (h d m) (p d m) (u d m) (min (h d m) (t d m/2)) (varpi d)).rank := by
  unfold originalRectangleNullity
  rw [original_roster_rectangle_nullity]
  exact Five.system_dim_le K _ _ _ _ _

theorem original_critical_strip_exact_of_minors (d m : ℕ) (hs : originalCriticalStripSquare d m)
    (b : Fin 5 → ℕ)
    (hb : ∀ j, Five.Minor (h d m) (p d m) (u d m) (min (h d m) (t d m/2)) (varpi d)
      j.val (b j))
    (hc : (h d m+1)*(p d m+1) - (∑ j, b j) ≤ (d+2).choose 2 - 10*(m+1).choose 2) :
    planeExact (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) := by
  exact original_critical_strip_exact_of_rectangle K d m hs
    ((original_rectangle_nullity_le_reduced K d m).trans
      ((Nat.sub_le_sub_left (Five.rank_lower b hb) _).trans hc))

theorem original_rectangle_and_plane_13326 :
    originalRectangleNullity K 13326 4214 = 1078 ∧
    planeDim (fun _ : Fin 10 => 4214) (universalGenericMarks K (ι := Fin 10)) 13327 = 1078 := by
  have hs : originalCriticalStripSquare 13326 4214 := by unfold originalCriticalStripSquare; decide
  have hc := (original_rectangle_nullity_eq_standard K 13326 4214 hs).trans (twice_dimension K)
  have hb : (13326+2).choose 2 - 10*(4214+1).choose 2 = 1078 := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
  have he := original_critical_strip_exact_of_rectangle K 13326 4214 hs (hc.trans hb.symm).le
  exact ⟨hc,(original_ten_equal_planeExact_binomial _ 13326 4214 he).trans hb⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
