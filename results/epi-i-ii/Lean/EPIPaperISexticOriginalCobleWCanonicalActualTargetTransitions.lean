import EPIPaperISexticOriginalCobleWCanonicalActualHorizontalEdges
import EPIPaperISexticOriginalCobleWCanonicalActualVerticalEdges
import EPIPaperISexticOriginalCobleWCanonicalActualTargetFrames
import EPIPaperISexticOriginalCobleWExplicitTargetTransitionsFromAtlas

/-! The actual canonical b itself satisfies the original ordered native
target edge transition equations. This public exact binder is independent
of constructing the named Hom iso and can be consumed by the actual
polynomial chart/rank argument on the same original W. -/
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
private abbrev S (d : ℕ) := originalCobleWCanonicalActualEulerPhysicalAtlas K d

private theorem actualCanonicalAtlasEdges (d : ℕ) :
    OriginalCobleWNativePhysicalAtlasEdges K (v K) (z K) d (S K d) where
  vertical a k l := original_Coble_W_actual_canonical_vertical_all_edges K d a k.down l.down
  horizontal a a' l := original_Coble_W_actual_canonical_horizontal_all_edges K d l a.down a'.down

set_option maxRecDepth 1600 in
theorem original_Coble_W_canonical_actual_target_transitions (d : ℕ) :
    OriginalCobleWExplicitTargetTransitions K (v K) (z K) d
      (originalCobleWCanonicalActualTargetFrames K d) := by
  let b : TargetFrames K (v K) (z K) d := originalCobleWCanonicalActualTargetFrames K d
  have hb : ∀ (p : Cell.{u}) (i : (S K d).ι p),
      restrictNativeFrame (B K (v K) d) (homOfLE ((S K d).L p i).inCell) (b p) =
        originalCobleWNativePhysicalCellFrame K (v K) (z K) d p ((S K d).L p i) :=
    original_Coble_W_canonical_actual_target_frame_read K d
  exact original_Coble_W_explicit_target_transitions_from_atlas_frame_readbacks K (v K) (z K) d
    (S K d) (actualCanonicalAtlasEdges K d) b hb

end EPIPaperISexticProj.E0AlgebraicSpecialization
