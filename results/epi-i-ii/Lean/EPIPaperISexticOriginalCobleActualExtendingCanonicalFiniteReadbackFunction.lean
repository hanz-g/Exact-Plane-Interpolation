import EPIPaperISexticOriginalCobleWCanonicalActualFramedPolynomialCells
import EPIPaperICobleWBranchSeries
/-! Name the literal finite polynomial map and the literal extending
restriction once, before proving any membership in geometric predicates.
No named-line iso or quotient theorem is elaborated here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev c : Cell.{u} := (ULift.up 1,ULift.up 0)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev A₀ (t : ℕ) := (AW K).obj (A K t)
private abbrev B₀ (d : ℕ) := (AW K).obj (B K d)

def originalCobleActualWCanonicalFiniteReadbackFunction (d t : ℕ) :
    (A₀ K t ⟶ B₀ K d) → WChartRing K :=
  fun m => originalCobleActualWPolynomialReadback K (v K) d t
    (originalCobleWCanonicalActualFramedPolynomialCell K d t c) m

def originalCobleActualExtendingToWRestrictionFunction (d t : ℕ) :
    (A K t ⟶ B K d) → (A₀ K t ⟶ B₀ K d) :=
  fun m => (AW K).map m

def originalCobleActualExtendingCanonicalFiniteReadbackFunction (d t : ℕ) :
    (A K t ⟶ B K d) → WChartRing K :=
  originalCobleActualWCanonicalFiniteReadbackFunction K d t ∘
    originalCobleActualExtendingToWRestrictionFunction K d t
end EPIPaperISexticProj.E0AlgebraicSpecialization
