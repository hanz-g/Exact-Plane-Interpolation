import EPIPaperISexticOriginalCobleActualExtendingResidueRawRangeLiteral
import EPIPaperISexticOriginalCobleActualWHomFiniteAllDegrees
import EPIActualQuotientRepresentativeFinrank
import EPIPaperISexticOriginalCobleOppositeActualWeightedSpaceLinear
import EPIPaperISexticOriginalCobleManuscriptConstraintMatrix

/-! The chosen Coble arc, family and finite polynomial cell. The matrix-rank argument is
separate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankScope
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox EPI.ProductTwistLaurentBounds
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
abbrev v := originalCobleDVRActualEulerCechArc K
abbrev z := originalCobleDVRSecondActualEulerProjection K
abbrev cell : Cell.{u} := (⟨1⟩,⟨0⟩)
abbrev P₀ (d t : ℕ) : OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
  originalCobleWCanonicalActualFramedPolynomialCell K d t cell
abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
abbrev H (d t : ℕ) := A K t ⟶ B K d
abbrev AW := Scheme.Modules.pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  Scheme.Modules.pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
abbrev HW (d t : ℕ) := (AW K).obj (A K t) ⟶ (AW K).obj (B K d)
abbrev j := (originalCobleDVRSecondGenericOpen K (v K)).ι
abbrev G (d t : ℕ) := (A K t).restrict (j K) ⟶ (B K d).restrict (j K)

end EPIPaperISexticProj.E0AlgebraicSpecialization.CobleNamedRankScope
