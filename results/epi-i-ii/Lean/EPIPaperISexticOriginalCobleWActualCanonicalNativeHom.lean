import EPIPaperISexticOriginalCobleWCanonicalActualTargetTransitions
import EPIPaperISexticOriginalCobleWNativeHomFromExplicitTargetTransitions

/-! The original §13.3 W native Hom line: all native physical
frames and edges belong to the actual original W, and the named
bidegree uses the verified original global Euler p_z. Both underlying
native extending modules use the actual same original marked family.
No chart, ratio, frame, or geometry hypotheses remain. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
def originalCobleWActualCanonicalNativeHomIso (d t : ℕ) :
    nativeLinearHomModuleSheaf (A K (v K) t) (B K (v K) d) ≅ D K (v K) (z K) d t :=
  originalCobleWNativeHomIsoCanonicalNamedBidegree_from_explicit_target_transitions K (v K) (z K) d t
    (originalCobleWCanonicalActualTargetFrames K d)
    (original_Coble_W_canonical_actual_target_transitions K d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
