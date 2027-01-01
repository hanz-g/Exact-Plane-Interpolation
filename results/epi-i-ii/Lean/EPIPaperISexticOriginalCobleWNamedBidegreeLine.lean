import EPIPaperISexticOriginalCobleDVRSecondWNativeSourceSignedIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-! The literal native O(h,q) candidate on the actual original W,
formed via the actual projection to the binary normalization, the
given Euler fibre projection, and the official site tensor. The
definition claims no existence of the fibre projection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

/-- Pull the two binary twists along the actual horizontal projection
and the supplied Euler fibre projection and take their true site
tensor product. No new sheaf, copy of W or monoidal import is used. -/
def originalCobleWNamedBidegreeLine
    (p_z : OriginalCobleDVRSecondGlobalExceptionalOverGamma K v ⟶ Proj (grade K))
    (h : ℤ) (q : ℕ) : (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).Modules :=
  TauCeti.SheafOfModules.tensorProduct
    (OriginalCobleDVRSecondGlobalExceptionalOverGamma K v).sheaf
    ((pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj (Proj.twistingSheaf (grade K) h))
    ((pullback p_z).obj (Proj.twistingSheaf (grade K) (q : ℤ)))

/-- Horizontal degree of the actual extending Hom; q=d/6
in the original extending target. -/
abbrev originalCobleWNativeExtendingHomDegree (d t : ℕ) : ℤ :=
  6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)

end EPIPaperISexticProj.E0AlgebraicSpecialization
