import EPIPaperISexticOriginalCobleWActualEulerNativePhysicalAtlas
import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct

/-! The genuine original W physical atlas is instantiated on the now
strict actual global Euler p_z, and its exact chosen A,Q,P. The actual
local Gamma_A and off-A maps are the strict global glued readbacks.
No further geometric hypotheses are supplied. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleWCanonicalActualEulerPhysicalAtlas (d : ℕ) :
    OriginalCobleWNativePhysicalAtlas.{u,u} K (originalCobleDVRActualEulerCechArc K)
      (originalCobleDVRSecondActualEulerProjection K) d :=
  originalCobleWActualEulerNativePhysicalAtlas K (originalCobleDVRActualEulerChosenFrame K)
    (originalCobleDVRActualEulerChosenFiniteOrdered K) (originalCobleDVRActualEulerChosenReciprocalOrdered K)
    (originalCobleDVRSecondActualEulerProjection K) d
    (originalCobleDVRSecondActualEulerProjection_GammaA K) (originalCobleDVRSecondActualEulerProjection_axis K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
