import EPIPaperISexticOriginalCobleWCanonicalActualEulerPhysicalAtlas

/-! Exact canonical target frames on the genuine original W. This is
the very same choice used by the final native Hom gluer; no independently
chosen polynomial module trivialization is introduced. -/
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
private abbrev S (d : ℕ) : OriginalCobleWNativePhysicalAtlas.{u,u} K (v K) (z K) d :=
  originalCobleWCanonicalActualEulerPhysicalAtlas K d

def originalCobleWCanonicalActualTargetFrames (d : ℕ) :
    TargetFrames K (v K) (z K) d :=
  originalCobleWNativePhysicalAtlasFrames K (v K) (z K) d (S K d)

set_option maxRecDepth 1600 in
theorem original_Coble_W_canonical_actual_target_frame_read
    (d : ℕ) (p : Cell.{u}) (i : (S K d).ι p) :
    restrictNativeFrame (B K (v K) d) (homOfLE ((S K d).L p i).inCell)
      (originalCobleWCanonicalActualTargetFrames K d p) =
        originalCobleWNativePhysicalCellFrame K (v K) (z K) d p ((S K d).L p i) :=
  original_Coble_W_native_physical_atlas_frames_read K (v K) (z K) d (S K d) p i

end EPIPaperISexticProj.E0AlgebraicSpecialization
