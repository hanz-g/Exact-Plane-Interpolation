import EPIPaperISexticOriginalCobleWActualReferenceVerticalRawWitness
import EPIPaperISexticOriginalCobleWActualFirstTwistDataEquality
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

private abbrev PD (p : Cell.{u}) := OriginalCobleWNativePhysicalCellFrameData K v p_z d p

set_option maxRecDepth 1600 in
theorem original_Coble_W_native_reference_vertical_first_twist_witness
    (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U))
    (hD : IsDomain Γ(F K v,U.val)) (e : O U.val.toScheme ≅ (L K v d).restrict U.val.ι)
    (a : Ax.{u}) (j k : Fin 2)
    (h₀ : (f K v)⁻¹ᵁ H K v U r s≤p_z⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K v U r s).closed=
      ((f K v)⁻¹ᵁ H K v U r s).topIso.inv (p_z.appLE (Xo K j) ((f K v)⁻¹ᵁ H K v U r s) h₀ (coord K j k)))
    (x : W K v) (hx : x∈E K v p_z a j k)
    (hr : f K v x∈V K v U r) (hs : f K v x∈V K v U s) :
    OriginalCobleWNativeReferenceVerticalPairWitness K v p_z d a j k
      (originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d (P a j) U r hD e)
      (originalCobleWNativePhysicalCellFrameData_of_first_twist K v p_z d (P a k) U s hD e) := by
  let e₀ := original_Coble_native_second_raw_ambient_frame K v U r d (d/6) e
  let e₁ := original_Coble_native_second_raw_ambient_frame K v U s d (d/6) e
  let b₀ := original_Coble_native_second_raw_target_section K v U r hD d (d/6) e
  let b₁ := original_Coble_native_second_raw_target_section K v U s hD d (d/6) e
  have hEq₀ := original_Coble_W_first_twist_data_eq_explicit_raw K v p_z d (P a j) U r hD e
  have hEq₁ := original_Coble_W_first_twist_data_eq_explicit_raw K v p_z d (P a k) U s hD e
  exact (congrArg₂ (OriginalCobleWNativeReferenceVerticalPairWitness K v p_z d a j k) hEq₀ hEq₁).mpr
    (original_Coble_W_native_reference_vertical_raw_witness K v p_z d U r s e₀ e₁ b₀ b₁ a j k h₀ h x hx hr hs)

end EPIPaperISexticProj.E0AlgebraicSpecialization
