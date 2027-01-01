import EPI.Ray
import EPI.RectangleSize
import EPI.ShiftStrip
import EPI.Rectangle.Ray2K0
import EPI.Rectangle.Ray2K1
import EPI.Rectangle.Ray2K2
import EPI.Rectangle.Ray2K3
import EPI.Rectangle.Ray2K4

/-! The complete finite-field computation for twice the highlighted class.
The final comparison to plane sections is stated separately. -/
namespace EPI.Sextic.Sample
open Matrix Module LinearMap BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

theorem five (j : Fin 5) : Block 118 21 8 114 j.val 308 := by
  fin_cases j
  · exact Ray2K0.verified
  · exact Ray2K1.verified
  · exact Ray2K2.verified
  · exact Ray2K3.verified
  · exact Ray2K4.verified

theorem five_ranks (j : Fin 5) :
    Fintype.card (Monomials 118 21 j.val) = width2 j ∧
    (character 118 21 8 114 j.val).rank = 308 ∧
    finrank F (ker (character 118 21 8 114 j.val).mulVecLin) = width2 j - 308 :=
  ⟨columns2 j,rank_character (five j) rows2,by rw [kernel_character (five j) rows2,columns2]⟩

abbrev doubleMatrix := allRows 118 21 8 114

theorem double_rank :
    doubleMatrix.rank = 1540 ∧ finrank F (ker doubleMatrix.mulVecLin) = 1078 :=
  rectangle_count five rows2 (by decide)

theorem double_match :
    min (h 13326 4214) (t 13326 4214 / 2) = 114 ∧
    Fintype.card (Col 118 21) = 2618 ∧
    finrank F (ker doubleMatrix.mulVecLin) = (χ 13326 4214).toNat := by
  refine ⟨by decide,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  · rw [double_rank.2]
    decide

theorem double_exact_of_comparison (K : Type*) [Field K] [CharZero K]
    (compare : genericDim (fun _ : Fin 10 => 4214) 13327 ≤
      finrank F (ker doubleMatrix.mulVecLin)) :
    genericExact K (fun _ : Fin 10 => 4214) 13327 :=
  exact_of_bound K (D := 13326) compare double_match.2.2.le

end
end EPI.Sextic.Sample
