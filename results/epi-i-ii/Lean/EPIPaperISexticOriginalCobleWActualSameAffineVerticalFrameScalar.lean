import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments
import EPIPaperISexticOriginalCobleWActualVerticalNativePhysicalFrames
import EPIPaperISexticOriginalCobleWNativeHomGeometry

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
private abbrev H (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U r s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j)⊓C K v p_z (P a k)
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_same_affine_vertical_scalar_of_raw_frame_reads
    (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U))
    (e₀ : O (V K v U r).toScheme ≅ (M K v d).restrict (V K v U r).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U r d (d/6) e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d (d/6) e₁)
    (a : Ax.{u}) (j k : Fin 2)
    (h₀ : (f K v)⁻¹ᵁ H K v U r s ≤ p_z⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K v U r s).closed=
      ((f K v)⁻¹ᵁ H K v U r s).topIso.inv
        (p_z.appLE (Xo K j) ((f K v)⁻¹ᵁ H K v U r s) h₀ (coord K j k)))
    (T : (W K v).Opens) (l : T≤(f K v)⁻¹ᵁ H K v U r s)
    (hT : T≤E K v p_z a j k)
    (F₀ F₁ : O T.toScheme ≅ (B K v d).restrict T.ι)
    (hF₀ : F₀=originalCobleWNativeTargetFrameOnPhysicalOpen K v U r d (d/6) e₀ b₀ T
      (l.trans ((f K v).preimage_mono (original_Coble_second_native_overlap_le_left_principal K v U r s)))
      (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) a.down T
         (hT.trans (inf_le_left.trans inf_le_left))))
    (hF₁ : F₁=originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d (d/6) e₁ b₁ T
      (l.trans ((f K v).preimage_mono (original_Coble_second_native_overlap_le_right_principal K v U r s)))
      (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) a.down T
         (hT.trans (inf_le_left.trans inf_le_left)))) :
    F₁.hom=(O T.toScheme).globalSectionsSmul
      (((W K v).homOfLE hT).appTop
        (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) :
          Γ((E K v p_z a j k).toScheme,⊤)))≫F₀.hom := by
  let ht := original_Coble_second_native_overlap_le_left_principal K v U r s
  let hs := original_Coble_second_native_overlap_le_right_principal K v U r s
  let z : Γ(T.toScheme,⊤) := ((W K v).homOfLE hT).appTop
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down j k ^ (d/6)) :
      Γ((E K v p_z a j k).toScheme,⊤))
  have hNative := original_Coble_W_actual_vertical_native_physical_frames_transition K v U r s d (d/6)
    ht hs e₀ e₁ b₀ b₁ p_z a.down j k h₀ h T l hT
  exact (congrArg Iso.hom hF₁).trans (hNative.trans
    (congrArg (fun m : O T.toScheme ⟶ (B K v d).restrict T.ι =>
      (O T.toScheme).globalSectionsSmul z≫m) (congrArg Iso.hom hF₀.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
