import EPICobleOppositeCompletedShiftCoordinateReadback
import EPICobleWeightedTriangularEigenCoefficient

/-! Change only the local coordinate at the two opposite points of
the SAME z-fibre. The exact old and opposite completed shifts differ
by translation of e by -2ψ; the triangular eigen array is reversed,
with no separate root or parameter chosen. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open Polynomial
open EPI.CobleOppositeActualFormalSquareRoot EPI.CobleWeightedPolynomialCoefficientIdeal
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K]

def oppositeCompletedTranslation (a : K) : ShiftRing K →+* ShiftRing K :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X-Polynomial.C (2*formalRoot a))

theorem original_completed_shift_opposite_translation (a : K) (ha : a ≠ 0) (F : WChartRing K) :
    completedShiftMap K (-a) F =
      (completedShiftMap K a F).comp (Polynomial.X-Polynomial.C (2*formalRoot a)) := by
  let E := oppositeCompletedTranslation K a
  have hC (r : PowerSeries K) : E (Polynomial.C r) = Polynomial.C r := Polynomial.eval₂_C _ _
  have hX : E Polynomial.X = Polynomial.X-Polynomial.C (2*formalRoot a) := Polynomial.eval₂_X _ _
  have hY : completedShiftYMap K (-a) = E.comp (completedShiftYMap K a) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, completedShiftYMap_at_C, completedShiftYMap_at_C, hC]
    · rw [RingHom.comp_apply, completedShiftYMap_at_X, completedShiftYMap_at_X]
      unfold completedShiftY
      rw [formalRoot_neg_of_nonzero a ha, map_add, hX, hC, map_neg, map_mul, map_ofNat]
      ring
  have hMap : completedShiftMap K (-a) = E.comp (completedShiftMap K a) := by
    apply Polynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, completedShiftMap_at_C, completedShiftMap_at_C]
      exact RingHom.congr_fun hY p
    · rw [RingHom.comp_apply, completedShiftMap_at_X, completedShiftMap_at_X, neg_sq, hC]
  exact RingHom.congr_fun hMap F

end EPIPaperI.CobleWBranchSeries

namespace EPI.CobleWeightedPolynomialCoefficientIdeal
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

theorem triangularEigenExpansion_opposite_translation
    (h : ℕ) (u₀ : R) (b : Fin (h+1) → R) :
    (triangularEigenExpansion h u₀ b).comp (Polynomial.X-Polynomial.C u₀) =
      triangularEigenExpansion h (-u₀) (fun j => b (Fin.revPerm j)) := by
  let E : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C
    (Polynomial.X-Polynomial.C u₀)
  have hC (r : R) : E (Polynomial.C r) = Polynomial.C r := Polynomial.eval₂_C _ _
  have hX : E Polynomial.X = Polynomial.X-Polynomial.C u₀ := Polynomial.eval₂_X _ _
  have hPlus : E (Polynomial.X+Polynomial.C u₀) = Polynomial.X := by
    rw [map_add,hX,hC,sub_add_cancel]
  change E (triangularEigenExpansion h u₀ b) = _
  unfold triangularEigenExpansion
  rw [map_sum]
  simp only [map_mul,map_pow,hC,hX,hPlus,map_neg,← sub_eq_add_neg]
  let f (j : Fin (h+1)) :=
    Polynomial.C (b (Fin.revPerm j))*(Polynomial.X^j.val*(Polynomial.X-Polynomial.C u₀)^(h-j.val))
  calc
    _ = ∑ j : Fin (h+1), f (Fin.revPerm j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
      have hv : (Fin.revPerm j).val = h-j.val := by rw [Fin.revPerm_apply,Fin.val_rev]; omega
      have hRevRev : Fin.revPerm (Fin.revPerm j) = j := by
        apply Fin.ext
        have hr : (Fin.revPerm (Fin.revPerm j)).val = h-(Fin.revPerm j).val := by
          rw [Fin.revPerm_apply,Fin.val_rev]
          omega
        rw [hr,hv]
        omega
      unfold f
      rw [hRevRev,hv,show h-(h-j.val) = j.val by omega]
      rw [mul_comm ((Polynomial.X-Polynomial.C u₀)^j.val) (Polynomial.X^(h-j.val))]
    _ = _ := Equiv.sum_comp Fin.revPerm f

end EPI.CobleWeightedPolynomialCoefficientIdeal
