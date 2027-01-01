import EPIPaperISexticOriginalHessianCleared
import EPIPaperISexticActualE0FiveLiftRosterCore

/-! The exact numerator is nonzero on both sides of the original
two-seed/five-rotation roster. Only reduce elements of the common ring. -/
noncomputable section
namespace EPIPaperISexticProj
local instance : Fact (Nat.Prime 1021) := ⟨PaperIFiveSextic.prime1021⟩

theorem literalOriginalHessSeed_residue (i : Fin 2) :
    literalSexticHessNumerator ((PaperIFiveSextic.baseA i)^5) =
      if i = 0 then 355 else 489 := by
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i) with rfl | rfl
  all_goals decide

theorem literalOriginalHessMate_residue (i : Fin 2) :
    literalSexticHessNumerator ((PaperIFiveSextic.baseB i)^5) =
      if i = 0 then 319 else 766 := by
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i) with rfl | rfl
  all_goals decide

variable {R : Type*} [CommRing R] {red : R →+* PaperIFiveSextic.F}
variable (d : ActualE0FiveLiftRoster R red)

theorem literalOriginalHess_left_residue (i : ActualE0PairIndex) :
    red (literalSexticHessNumerator ((d.left i)^5)) =
      if i.1 = 0 then 355 else 489 := by
  rw [literalSexticHessNumerator_map, ActualE0FiveLiftRoster.left,
    mul_pow, d.rotation_fifth, one_mul, map_pow, d.seed_residue]
  exact literalOriginalHessSeed_residue i.1

theorem literalOriginalHess_right_residue (i : ActualE0PairIndex) :
    red (literalSexticHessNumerator ((d.right i)^5)) =
      if i.1 = 0 then 319 else 766 := by
  rw [literalSexticHessNumerator_map, ActualE0FiveLiftRoster.right, ActualE0FiveLiftRoster.left,
    mul_left_comm (d.quotient i.1), mul_pow, d.rotation_fifth, one_mul, map_pow, d.mate_residue]
  exact literalOriginalHessMate_residue i.1

variable {K : Type*} [Field K] (inc : R →+* K)

theorem literalOriginalHess_branchNumerator_ne_zero
    (hinj : Function.Injective inc) (i : ActualE0BranchIndex) :
    literalSexticHessNumerator ((inc (d.branch i))^5) ≠ 0 := by
  intro hK
  have hR : literalSexticHessNumerator ((d.branch i)^5) = 0 := by
    apply hinj
    rw [literalSexticHessNumerator_map, map_pow, map_zero]
    exact hK
  have hf := congrArg red hR
  rw [map_zero] at hf
  rcases i with ⟨side, i⟩
  cases side
  · change red (literalSexticHessNumerator ((d.left i)^5)) = 0 at hf
    rw [literalOriginalHess_left_residue d i] at hf
    split at hf
    · exact (by decide : (355 : PaperIFiveSextic.F) ≠ 0) hf
    · exact (by decide : (489 : PaperIFiveSextic.F) ≠ 0) hf
  · change red (literalSexticHessNumerator ((d.right i)^5)) = 0 at hf
    rw [literalOriginalHess_right_residue d i] at hf
    split at hf
    · exact (by decide : (319 : PaperIFiveSextic.F) ≠ 0) hf
    · exact (by decide : (766 : PaperIFiveSextic.F) ≠ 0) hf

theorem literalOriginalHess_branchDiscriminant_ne_zero
    (hinj : Function.Injective inc) (i : ActualE0BranchIndex) (u v : K)
    (hu : u * inc (d.branch i) = (inc (d.branch i))^5+1)
    (hv : v * (inc (d.branch i))^2 = 89*(inc (d.branch i))^5+1) :
    literalSexticHessDiscriminant u v ≠ 0 := by
  intro h
  apply literalOriginalHess_branchNumerator_ne_zero d inc hinj i
  rw [← literalSexticHessDiscriminant_clear (inc (d.branch i)) u v hu hv, h, zero_mul]

end EPIPaperISexticProj
