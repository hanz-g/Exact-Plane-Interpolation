import EPISchemeStructuralRightFramePackaged

/-! Specialize only the data package to the original four arrows. No
statement compares two concrete dependent pushforward Γ morphisms here. -/
namespace EPIPaperI.CriticalOriginalRelativeActualRightFramePackaged
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPISchemeStructuralRightFramePackaged
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

def actualOriginalClosedRightFrameData (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    StructuralRightFrameData (actualWeightedOnProperRelative p hp n).subscheme :=
  structuralRightFrameData (original_weighted_closed_factors_to_X0 p hp n)
    (XZeroOpen (Base k)).ι (actualWeightedOnProperRelative p hp n).subschemeι
    (originalRelativeTwoOpenProjection p hp)
    (original_weighted_closed_factors_to_X0_comp p hp n) (XZeroOpen (Base k))

end
end EPIPaperI.CriticalOriginalRelativeActualRightFramePackaged
