import EPIPaperISexticOriginalCobleActualEulerBranchLocalization
import EPIPaperISexticOriginalAOrderedDifferences

/-! The affine localization at the genuine other nineteen branch factors
contains exactly the named (a,a²) point. Its residue on the original
SrcA is the literal normalized ordered branch evaluation, not merely
an unspecified rational point. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev d := originalCobleActualEulerBranchDenominator K
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev ε (i : ActualE0BranchIndex) : (K[X])[X] →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom (a K i)) ((a K i)^2)
private abbrev b (i : ActualE0BranchIndex) := (originalOrderedABranchRead K i).toRingHom

def originalCobleActualEulerBranchPointRead (i : ActualE0BranchIndex) :
    L K i →+* K :=
  IsLocalization.Away.lift (S := L K i) (g := ε K i) (d K i)
    (isUnit_iff_ne_zero.mpr (originalCobleActualEulerBranchDenominator_at_branch_ne_zero K i))

theorem originalCobleActualEulerBranchPointRead_polynomial (i : ActualE0BranchIndex)
    (p : (K[X])[X]) :
    originalCobleActualEulerBranchPointRead K i (ι K i p) = ε K i p :=
  IsLocalization.Away.lift_eq (S := L K i) (g := ε K i) (d K i)
    (isUnit_iff_ne_zero.mpr (originalCobleActualEulerBranchDenominator_at_branch_ne_zero K i)) p

theorem originalCobleActualEulerBranchPointRead_original_base (i : ActualE0BranchIndex) :
    (originalCobleActualEulerBranchPointRead K i).comp (originalCobleActualEulerBranchBaseMap K i) =
      b K i := by
  let _ : Algebra (SrcZ K) (SrcA K) := (zToA K).toAlgebra
  let _ : IsLocalization.Away (zCoord K) (SrcA K) := AChart_localization K
  apply IsLocalization.ringHom_ext (Submonoid.powers (zCoord K))
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := zPoly_surjective K x
  change originalCobleActualEulerBranchPointRead K i
      (originalCobleActualEulerBranchBaseMap K i (actualAChartXZPolynomial K p)) =
    originalOrderedABranchRead K i (actualAChartXZPolynomial K p)
  calc
    _ = originalCobleActualEulerBranchPointRead K i (ι K i (Polynomial.C p)) :=
      congrArg (originalCobleActualEulerBranchPointRead K i)
        (originalCobleActualEulerBranchBaseMap_polynomial K i p)
    _ = ε K i (Polynomial.C p) := originalCobleActualEulerBranchPointRead_polynomial K i _
    _ = p.eval (a K i) := Polynomial.eval₂_C _ _
    _ = _ := (originalOrderedABranchRead_polynomial K i p).symm

theorem originalCobleActualEulerBranchPointRead_zero_slope (i : ActualE0BranchIndex) :
    originalCobleActualEulerBranchPointRead K i
      (ι K i (Polynomial.X-(Polynomial.C Polynomial.X)^2)) = 0 := by
  refine (originalCobleActualEulerBranchPointRead_polynomial K i _).trans ?_
  have hx : ε K i Polynomial.X=(a K i)^2 := Polynomial.eval₂_X _ _
  have hy : ε K i (Polynomial.C Polynomial.X)=a K i :=
    (Polynomial.eval₂_C _ _).trans Polynomial.eval_X
  calc
    _ = ε K i Polynomial.X-(ε K i (Polynomial.C Polynomial.X))^2 :=
      (map_sub (ε K i) _ _).trans
        (congrArg (fun z => ε K i Polynomial.X-z) (map_pow (ε K i) _ 2))
    _ = (a K i)^2-(a K i)^2 := congrArg₂ (· - ·) hx (congrArg (·^2) hy)
    _ = 0 := sub_self _

end EPIPaperISexticProj.E0AlgebraicSpecialization
