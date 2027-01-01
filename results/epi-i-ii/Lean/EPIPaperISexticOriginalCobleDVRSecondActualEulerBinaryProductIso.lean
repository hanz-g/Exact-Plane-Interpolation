import EPIPaperISexticOriginalCobleDVRSecondActualEulerPolynomialCells

/-! The actual original W is not merely locally a product: the two
actual ruling legs give its literal global isomorphism to binary
Proj times binary Proj over the original field. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev p := standardBinaryProjection K

def originalCobleDVRSecondActualEulerBinaryProductIso :
    W K ≅ pullback (p K) (p K) :=
  (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K).isoPullback

theorem originalCobleDVRSecondActualEulerBinaryProductIso_y :
    (originalCobleDVRSecondActualEulerBinaryProductIso K).hom≫pullback.fst (p K) (p K)=
      originalCobleDVRSecondActualEulerBaseProjection K :=
  (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K).isoPullback_hom_fst

theorem originalCobleDVRSecondActualEulerBinaryProductIso_z :
    (originalCobleDVRSecondActualEulerBinaryProductIso K).hom≫pullback.snd (p K) (p K)=
      originalCobleDVRSecondActualEulerProjection K :=
  (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K).isoPullback_hom_snd

end EPIPaperISexticProj.E0AlgebraicSpecialization
