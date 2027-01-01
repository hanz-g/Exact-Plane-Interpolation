import EPIPaperISexticOriginalCobleDVRSecondActualEulerPolynomialCells
import EPIPaperICobleStandardBinaryProductLaurentArrows

/-! Actual horizontal and vertical Laurent opens of the same original
W Euler product, with the literal maps into adjacent genuine
polynomial cells.  These are the geometric inputs for native frame and
weighted coefficient gluing; no module gluing is repeated here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIPaperI.CobleSecondBlowupChart LaurentPolynomial
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev py := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev h := originalCobleDVRSecondActualEulerBinaryProduct_cartesian K

def originalCobleDVRSecondActualEulerHorizontalLaurentArrow (i j : Fin 2) :
    Spec (CommRingCat.of ((LaurentPolynomial K)[X])) ⟶ W K :=
  Spec.map (CommRingCat.ofHom (standardBinaryProductHorizontalLaurentMap K false))≫
    originalCobleDVRSecondActualEulerPolynomialCell K i j

instance originalCobleDVRSecondActualEulerHorizontalLaurentArrow_open (i j : Fin 2) :
    IsOpenImmersion (originalCobleDVRSecondActualEulerHorizontalLaurentArrow K i j) :=
  standardBinaryProductHorizontalLaurentArrow_open K (py K) (pz K) (h K) i j

theorem originalCobleDVRSecondActualEulerHorizontalLaurentArrow_right (i j : Fin 2) :
    originalCobleDVRSecondActualEulerHorizontalLaurentArrow K i j =
      Spec.map (CommRingCat.ofHom (standardBinaryProductHorizontalLaurentMap K true))≫
        originalCobleDVRSecondActualEulerPolynomialCell K i.rev j :=
  standardBinaryProductHorizontalLaurentArrow_eq K (py K) (pz K) (h K) i j

def originalCobleDVRSecondActualEulerVerticalLaurentArrow (i j : Fin 2) :
    Spec (CommRingCat.of (LaurentPolynomial (K[X]))) ⟶ W K :=
  Spec.map (CommRingCat.ofHom (standardBinaryProductVerticalLaurentMap K false))≫
    originalCobleDVRSecondActualEulerPolynomialCell K i j

instance originalCobleDVRSecondActualEulerVerticalLaurentArrow_open (i j : Fin 2) :
    IsOpenImmersion (originalCobleDVRSecondActualEulerVerticalLaurentArrow K i j) :=
  standardBinaryProductVerticalLaurentArrow_open K (py K) (pz K) (h K) i j

theorem originalCobleDVRSecondActualEulerVerticalLaurentArrow_right (i j : Fin 2) :
    originalCobleDVRSecondActualEulerVerticalLaurentArrow K i j =
      Spec.map (CommRingCat.ofHom (standardBinaryProductVerticalLaurentMap K true))≫
        originalCobleDVRSecondActualEulerPolynomialCell K i j.rev :=
  standardBinaryProductVerticalLaurentArrow_eq K (py K) (pz K) (h K) i j

end EPIPaperISexticProj.E0AlgebraicSpecialization
