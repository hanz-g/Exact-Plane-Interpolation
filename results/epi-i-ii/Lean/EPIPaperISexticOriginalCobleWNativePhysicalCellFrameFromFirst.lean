import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameData
import EPIPaperISexticOriginalCobleDVRSecondPhysicalRawTargetFrame

/-! Actual Euler-cell physical frame data from the genuine native
first-family marked plane twist frame and one true second Rees row.
The physical open is the literal Euler cell intersected with the
actual native principal open pulled back to W, not a modeled chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPIPaperISexticProj OriginalWNativeHomGeometry
open EPIPaperI.CobleSecondBlowupChart BiranII
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev P (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev L := originalCobleDVRFirstMarkedPlaneTwist K v d (2*(d/6))
private abbrev D (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

def originalCobleWNativePhysicalCellFrameData_of_first_twist
    (p : Cell.{u}) (U : (F K v).affineOpens) (r : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val)) (e : O U.val.toScheme ≅ (L K v d).restrict U.val.ι) :
    D K v p_z d p where
  affine := U
  index := r
  ambient := original_Coble_native_second_raw_ambient_frame K v U r d (d/6) e
  included := original_Coble_native_second_raw_target_section K v U r hD d (d/6) e
  physical := C K v p_z p ⊓ (f K v) ⁻¹ᵁ P K v U r
  inCell := inf_le_left
  inNative := inf_le_right

theorem original_Coble_W_physical_cell_covered_by_actual_native_frame_data
    (p : Cell.{u})
    (h : ∀ x : W K v, x∈C K v p_z p →
      ∃ (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)),
        IsDomain Γ(F K v,U.val) ∧ Nonempty (O U.val.toScheme ≅ (L K v d).restrict U.val.ι) ∧
          x ∈ (f K v) ⁻¹ᵁ P K v U r) :
    C K v p_z p ≤ ⨆ A : D K v p_z d p, A.physical := by
  intro x hx
  obtain ⟨U,r,hD,⟨e⟩,hr⟩ := h x hx
  let A := originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d p U r hD e
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨A,⟨hx,hr⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
