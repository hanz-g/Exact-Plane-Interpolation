import EPIPaperISexticOriginalCobleDVRFirstPhysicalUnitCutFramePrerequisites
import EPIPaperISexticOriginalCobleDVRFirstPhysicalAmbientFrame

/-! Install the actual raw first-family product frame on the chosen
canonical moving unit cut. The regular first ideal generator is
supplied by the actual strict chart, no additional assumption. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v))
  (originalCobleDVRSelectedReesDenominator K v t (1 : Plane K))
private abbrev U (t : actualReesIndex (J K v)) (f : B K v t) :=
  originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f

def original_Coble_DVR_canonical_unit_cut_ambient_frame
    (t : actualReesIndex (J K v)) (f : B K v t) (d m : ℕ) :
    (show (U K v t f).val.toScheme.Modules from SheafOfModules.unit (U K v t f).val.toScheme.ringCatSheaf) ≅
      (originalCobleDVRFirstMarkedPlaneTwist K v d m).restrict (U K v t f).val.ι := by
  let h := original_Coble_DVR_unit_cut_first_regular_radius K v t f
  let u := Classical.choose h
  have hu := Classical.choose_spec h
  exact original_Coble_DVR_first_physical_ambient_frame K v (U K v t f) 0
    (originalCobleDVRPlane_X₀_degree K) (original_Coble_DVR_unit_cut_le_plane_Xzero K v t f) u hu.1 hu.2 d m

end EPIPaperISexticProj.E0AlgebraicSpecialization
