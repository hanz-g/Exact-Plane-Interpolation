import EPIPaperISexticOriginalCobleSeamOverlap
import EPIPaperISexticOriginalCobleWZeroOldCoefficient

/-! Paper I §13.3: transition of the old normal and of the actual
W-zero coefficient, under the two balanced affine seam charts. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial
universe u
variable (K : Type u) [Field K]

local instance originalCobleOldCoeffTransitionCommRing : CommRing (OriginalCobleSeamRing K) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial K))))

def originalCobleOldChartMap :
    OriginalCobleSeamRing K →+* OriginalCobleSeamOldArm K :=
  Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K)

theorem originalCobleOldChartZ_read :
    originalCobleOldChartMap K (originalCobleSeamZ K) =
      (originalCobleOldChartMap K (originalCobleSeamY K))^2 := by
  let m := originalCobleOldChartMap K
  let d : OriginalCobleSeamRing K := Polynomial.C (originalCobleSeamGraph K)
  have hd : d ∈ originalCobleSeamStrictArmIdeal K :=
    (Ideal.mem_span_singleton (x := d) (y := d)).mpr (dvd_refl d)
  have hd₀ : m d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
  exact sub_eq_zero.mp ((originalCobleSeamGraph_map K m).symm.trans hd₀)

def originalCobleOldComplementV : OriginalCobleSeamOldArm K :=
  (originalCobleOldChartMap K (originalCobleSeamY K))^2 *
  originalCobleOldChartMap K (originalCobleSeamZ K) * originalCobleSeamStrictNormal K

/-- The complementary normal coordinate restricts to y⁴v on the
original old arm before localizing to y≠0. -/
theorem originalCobleOldComplementV_read :
    originalCobleOldComplementV K =
      (originalCobleOldChartMap K (originalCobleSeamY K))^4 * originalCobleSeamStrictNormal K := by
  rw [originalCobleOldComplementV, originalCobleOldChartZ_read]
  ring

/-- Cleared transition for the coefficient of an actual section killed by W.
On the indicated overlap y is a unit, so the same section has coefficient
multiplied by y⁻⁴ in the complementary normal frame, before any separate
line-bundle frame rescaling. -/
theorem originalCobleOldCoefficientComplement_read (s : OriginalCobleSeamSpecialFiber K)
    (hs : originalCobleSeamToRuledArm K s = 0) :
    originalCobleOldComplementV K * originalCobleWZeroOldCoefficient K s hs =
      (originalCobleOldChartMap K (originalCobleSeamY K))^4 * originalCobleSeamToStrictArm K s := by
  calc
    _ = ((originalCobleOldChartMap K (originalCobleSeamY K))^4 *
        originalCobleSeamStrictNormal K) * originalCobleWZeroOldCoefficient K s hs :=
      congrArg (fun v : OriginalCobleSeamOldArm K => v * originalCobleWZeroOldCoefficient K s hs)
        (originalCobleOldComplementV_read K)
    _ = _ := (mul_assoc _ _ _).trans
      (congrArg (fun x : OriginalCobleSeamOldArm K =>
        (originalCobleOldChartMap K (originalCobleSeamY K))^4 * x)
        (originalCobleWZeroOldCoefficient_spec K s hs))

end EPIPaperISexticProj
