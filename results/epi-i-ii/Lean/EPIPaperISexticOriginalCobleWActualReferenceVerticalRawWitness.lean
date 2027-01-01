import EPIPaperISexticOriginalCobleWNativeReferenceVerticalWitnessData
import EPIPaperISexticOriginalCobleWNativeSameAffineVerticalIntersectionScalar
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
theorem original_Coble_W_native_reference_vertical_raw_witness
    (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U))
    (e₀ : O (V K v U r).toScheme ≅ (M K v d).restrict (V K v U r).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U r d (d/6) e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d (d/6) e₁)
    (a : Ax.{u}) (j k : Fin 2)
    (h₀ : (f K v)⁻¹ᵁ H K v U r s≤p_z⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K v U r s).closed=
      ((f K v)⁻¹ᵁ H K v U r s).topIso.inv (p_z.appLE (Xo K j) ((f K v)⁻¹ᵁ H K v U r s) h₀ (coord K j k)))
    (x : W K v) (hx : x∈E K v p_z a j k)
    (hr : f K v x∈V K v U r) (hs : f K v x∈V K v U s) :
    OriginalCobleWNativeReferenceVerticalPairWitness K v p_z d a j k
      (originalCobleWExplicitSameAffineVerticalCellData K v p_z d (P a j) U r e₀ b₀)
      (originalCobleWExplicitSameAffineVerticalCellData K v p_z d (P a k) U s e₁ b₁) := by
  let A₀ := originalCobleWExplicitSameAffineVerticalCellData K v p_z d (P a j) U r e₀ b₀
  let A₁ := originalCobleWExplicitSameAffineVerticalCellData K v p_z d (P a k) U s e₁ b₁
  let T := A₀.physical⊓A₁.physical
  let l₀ : T≤A₀.physical := inf_le_left
  let l₁ : T≤A₁.physical := inf_le_right
  have hxT : x∈T := ⟨⟨hx.1,hr⟩,⟨hx.2,hs⟩⟩
  exact native_reference_vertical_pair_witness_intro K v p_z d a j k A₀ A₁ T l₀ l₁ ⟨x,hxT⟩
    (originalCobleWNativeSameAffineVerticalIntersectionScalar K v p_z d U r s e₀ e₁ b₀ b₁ a j k h₀ h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
