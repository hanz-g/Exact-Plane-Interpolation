import EPIPaperISexticOriginalCobleRectangleActualMatrixEntries

/-! Paper I §13.6: the precise Laurent shift z^{-varpi} is a shift in the actual localization of
the original W polynomial chart at z. At every opposite branch the original branchSeriesMap
extends to that localization, and this shift is multiplication by a genuine unit. Thus the
weighted jet ideals give exactly the same constraints, rather than the same individual matrix
entries. No finite rank is evaluated. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev OriginalCobleRectangleZLaurent := Localization.Away (Z K)

def originalCobleRectangleLaurentShift (w : ℕ) (G : WChartRing K) :
    OriginalCobleRectangleZLaurent K :=
  selfZPow (Z K) (OriginalCobleRectangleZLaurent K) (-(w:ℤ)) *
    algebraMap (WChartRing K) (OriginalCobleRectangleZLaurent K) G

theorem original_Coble_rectangle_Laurent_shift_monomial (w i j : ℕ) :
    originalCobleRectangleLaurentShift K w (originalCobleRectangleMonomial K i j) =
      algebraMap (WChartRing K) (OriginalCobleRectangleZLaurent K) ((Y K)^i) *
        selfZPow (Z K) (OriginalCobleRectangleZLaurent K) ((j:ℤ)-(w:ℤ)) := by
  have hMon : originalCobleRectangleMonomial K i j=(Y K)^i*(Z K)^j := by
    simp only [originalCobleRectangleMonomial,Y,Z,map_pow]
  rw [originalCobleRectangleLaurentShift,hMon,map_mul,
    map_pow (algebraMap (WChartRing K) (OriginalCobleRectangleZLaurent K)) (Z K) j,
    ←selfZPow_natCast (Z K) (OriginalCobleRectangleZLaurent K) j,
    sub_eq_add_neg,selfZPow_add]
  ring

theorem original_Coble_rectangle_branchPoint_Z_ne (a : K) (ha : a≠0) :
    branchPointEval K a (Z K)≠0 := by
  change (Polynomial.X : WChartRing K).eval₂ (Polynomial.evalRingHom a) (a^2)≠0
  rw [Polynomial.eval₂_X]
  exact pow_ne_zero _ ha

def originalCobleRectangleLaurentBranchReadback (a : K) (ha : a≠0) :
    OriginalCobleRectangleZLaurent K →+* BranchSeries K :=
  branchSeriesMap_on_away K a (Z K) (original_Coble_rectangle_branchPoint_Z_ne K a ha)

theorem original_Coble_rectangle_Laurent_branch_polynomial (a : K) (ha : a≠0)
    (G : WChartRing K) :
    originalCobleRectangleLaurentBranchReadback K a ha
      (algebraMap (WChartRing K) (OriginalCobleRectangleZLaurent K) G) =
      branchSeriesMap K a G :=
  branchSeriesMap_on_away_eq K a (Z K) (original_Coble_rectangle_branchPoint_Z_ne K a ha) G

theorem original_Coble_rectangle_Laurent_branch_weight_iff
    (a : K) (ha : a≠0) (w u : ℕ) (G : WChartRing K) :
    (branchParameter K)^u ∣
      originalCobleRectangleLaurentBranchReadback K a ha
        (originalCobleRectangleLaurentShift K w G) ↔
      (branchParameter K)^u ∣ branchSeriesMap K a G := by
  let R := OriginalCobleRectangleZLaurent K
  let f := originalCobleRectangleLaurentBranchReadback K a ha
  have hunit : IsUnit (selfZPow (Z K) R (-(w:ℤ))) :=
    isUnit_iff_exists_inv.mpr
      ⟨selfZPow (Z K) R (w:ℤ),selfZPow_neg_mul (Z K) R (w:ℤ)⟩
  have hu : IsUnit (f (selfZPow (Z K) R (-(w:ℤ)))) := hunit.map f
  rw [originalCobleRectangleLaurentShift,map_mul]
  change (branchParameter K)^u ∣
    f (selfZPow (Z K) R (-(w:ℤ)))*f (algebraMap (WChartRing K) R G) ↔ _
  rw [hu.dvd_mul_left,
    show f (algebraMap (WChartRing K) R G) = branchSeriesMap K a G from
      original_Coble_rectangle_Laurent_branch_polynomial K a ha G]

variable [CharZero K] [IsAlgClosed K]

def originalCobleRectangleOppositeLaurentReadback (i : ActualE0BranchIndex) :
    OriginalCobleRectangleZLaurent K →+* BranchSeries K :=
  originalCobleRectangleLaurentBranchReadback K (-originalCobleEulerAllBranchParameter K i)
    (neg_ne_zero.mpr (originalCobleOppositeBranchParameter_ne_zero K i))

theorem original_Coble_rectangle_weight_rows_zero_iff_Laurent_shift
    (p u w : ℕ) (G : WChartRing K) (hP : G.natDegree≤p) :
    originalCobleRectangleWeightRowsLinear K p u G=0 ↔
      ∀ i : ActualE0BranchIndex, (branchParameter K)^u ∣
        originalCobleRectangleOppositeLaurentReadback K i
          (originalCobleRectangleLaurentShift K w G) := by
  rw [original_Coble_rectangle_weight_rows_zero_iff K p u G hP]
  constructor
  · intro h i
    exact (original_Coble_rectangle_Laurent_branch_weight_iff K
      (-originalCobleEulerAllBranchParameter K i)
      (neg_ne_zero.mpr (originalCobleOppositeBranchParameter_ne_zero K i))
      w u G).mpr (h i)
  · intro h i
    exact (original_Coble_rectangle_Laurent_branch_weight_iff K
      (-originalCobleEulerAllBranchParameter K i)
      (neg_ne_zero.mpr (originalCobleOppositeBranchParameter_ne_zero K i))
      w u G).mp (h i)

end EPIPaperISexticProj.E0AlgebraicSpecialization
