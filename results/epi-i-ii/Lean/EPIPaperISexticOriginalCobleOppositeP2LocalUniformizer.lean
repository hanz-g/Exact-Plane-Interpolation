import EPIPaperISexticOriginalCobleOppositeParity
import Mathlib.RingTheory.PowerSeries.Inverse

/-! In the real completed local ring at each original marked z-fibre,
the actual determinant factor P₂ has exactly one uniformizer factor.
The remaining residue is the signed product of the other 19 square gaps. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open scoped BigOperators PowerSeries
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K

abbrev originalCobleOppositeLocalZ (i : ActualE0BranchIndex) : PowerSeries K :=
  PowerSeries.C ((a K i)^2) + PowerSeries.X

def originalCobleOppositeLocalP2Residual (i : ActualE0BranchIndex) : PowerSeries K :=
  ∏ j ∈ Finset.univ.erase i, (originalCobleOppositeLocalZ K i - PowerSeries.C ((a K j)^2))

theorem originalCobleOppositeLocalP2Residual_constant (i : ActualE0BranchIndex) :
    PowerSeries.constantCoeff (originalCobleOppositeLocalP2Residual K i) =
      ∏ j ∈ Finset.univ.erase i, ((a K i)^2 - (a K j)^2) := by
  simp only [originalCobleOppositeLocalP2Residual,originalCobleOppositeLocalZ,map_prod,map_sub,map_add,
    PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero]

theorem originalCobleOppositeLocalP2Residual_isUnit (i : ActualE0BranchIndex) :
    IsUnit (originalCobleOppositeLocalP2Residual K i) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [originalCobleOppositeLocalP2Residual_constant]
  apply isUnit_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
    sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) ((twenty_squares K h).symm)))

theorem originalCobleOppositeLocalP2_factor (i : ActualE0BranchIndex) :
    (originalCobleOppositeP2 K).eval₂ PowerSeries.C (originalCobleOppositeLocalZ K i) =
      PowerSeries.X * originalCobleOppositeLocalP2Residual K i := by
  let f := fun j : ActualE0BranchIndex => Polynomial.X - Polynomial.C ((a K j)^2)
  let Z := originalCobleOppositeLocalZ K i
  let r : Polynomial K →+* PowerSeries K := Polynomial.eval₂RingHom PowerSeries.C Z
  have hProd : originalCobleOppositeP2 K = f i * ∏ j ∈ Finset.univ.erase i, f j :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  have hF (j : ActualE0BranchIndex) : r (f j) = Z - PowerSeries.C ((a K j)^2) := by
    change (Polynomial.X - Polynomial.C ((a K j)^2)).eval₂ PowerSeries.C Z = _
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]
  have hi : r (f i) = PowerSeries.X := by
    rw [hF]
    change (PowerSeries.C ((a K i)^2) + PowerSeries.X) - PowerSeries.C ((a K i)^2) = _
    exact add_sub_cancel_left _ _
  change r (originalCobleOppositeP2 K) = _
  rw [hProd,map_mul,hi,map_prod]
  change PowerSeries.X * (∏ j ∈ Finset.univ.erase i, r (f j)) =
    PowerSeries.X * (∏ j ∈ Finset.univ.erase i, (Z - PowerSeries.C ((a K j)^2)))
  exact congrArg (fun w : PowerSeries K => PowerSeries.X * w)
    (Finset.prod_congr rfl (fun j _ => hF j))

end EPIPaperISexticProj.E0AlgebraicSpecialization
