import EPIPaperISexticOriginalCobleWActualSameAffineVerticalFrameRead
import EPIPaperISexticOriginalCobleWActualSameAffineVerticalFrameScalar

/-! On one genuine same-affine pair, the actual native chosen physical
frames give the literal target edge scalar. This is the reference
Gamma_A witness in the integral-W vertical descent route. Both frames
come from the exact first-family native marked twist on that affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev L := originalCobleDVRFirstMarkedPlaneTwist K v d (2*(d/6))
private abbrev H (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U r s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j)⊓C K v p_z (P a k)
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

/-- The explicit record is the same genuine first-twist record when
its raw ambient frame and included product section are supplied. -/
theorem original_Coble_W_first_twist_data_eq_explicit_raw (p : Cell.{u})
    (U : (F K v).affineOpens) (r : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val)) (e : O U.val.toScheme ≅ (L K v d).restrict U.val.ι) :
    originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d p U r hD e =
      originalCobleWExplicitSameAffineVerticalCellData K v p_z d p U r
        (original_Coble_native_second_raw_ambient_frame K v U r d (d/6) e)
        (original_Coble_native_second_raw_target_section K v U r hD d (d/6) e) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
