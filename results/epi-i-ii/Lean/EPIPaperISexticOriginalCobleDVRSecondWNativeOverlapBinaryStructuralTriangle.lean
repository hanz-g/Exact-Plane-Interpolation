import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapBinaryGammaArrow
import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapCoordinateData
import EPIActualAffineOpenPullbackCoordinateProjectionTriangle

/-! True native W overlap structural map from the original binary
Gamma: read on the certified actual quotient and factor through the
same actual centre-affine coefficient, preserving every section. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenPullbackCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev Q (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  reesOverlap (I K v U) t s ⧸ nativeExceptionalOverlapIdeal (I K v U) t s
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondGlobalAmbientNativeOverlap
private abbrev w := originalCobleDVRSecondWNativeOverlapToW
private abbrev f := originalCobleDVRSecondGlobalWToSecond
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev T (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  f K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

theorem original_Coble_W_native_overlap_binary_axis_containment
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (V : (Proj (grade K)).Opens) (hV : ⊤ ≤ (e K v U) ⁻¹ᵁ V) :
    T K v U t s ≤ (p K v) ⁻¹ᵁ V := by
  let φ := CommRingCat.ofHom (originalCobleWNativeOverlapBaseCoefficient K v U t s)
  let q := Spec.map φ
  have hQ : ⊤ ≤ (q ≫ e K v U) ⁻¹ᵁ V :=
    q.preimage_top.ge.trans (q.preimage_mono hV)
  have hW : ⊤ ≤ (w K v U t s ≫ p K v) ⁻¹ᵁ V :=
    hQ.trans (congrArg (fun a : Spec (CommRingCat.of (Q K v U t s)) ⟶ Proj (grade K) => a ⁻¹ᵁ V)
      (original_Coble_W_native_overlap_projects_to_actual_binary_Gamma K v U t s)).ge
  exact actual_affine_pullback_projection_containment (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s) (p K v) V hW

theorem original_Coble_W_native_overlap_binary_structural_triangle
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (V : (Proj (grade K)).Opens) (hV : ⊤ ≤ (e K v U) ⁻¹ᵁ V) :
    let hT := original_Coble_W_native_overlap_binary_axis_containment K v U t s V hV
    (p K v).appLE V (T K v U t s) hT ≫ (T K v U t s).topIso.inv ≫
      originalCobleWNativeOverlapRead K v U t s =
        CommRingCat.ofHom ((originalCobleWNativeOverlapBaseCoefficient K v U t s).comp
          (originalCobleDVRSecondAxisNativeRead K v U V hV)) :=
  actual_affine_pullback_projected_map_triangle (j K v U t s) (w K v U t s) (f K v)
    (originalCobleDVRSecondWNativeOverlapQuotientMap K v U t s)
    (originalCobleWNativeOverlapCoordinateData K v U t s)
    (p K v) (e K v U) (CommRingCat.ofHom (originalCobleWNativeOverlapBaseCoefficient K v U t s))
    (original_Coble_W_native_overlap_projects_to_actual_binary_Gamma K v U t s)
    V hV (original_Coble_W_native_overlap_binary_axis_containment K v U t s V hV)

end EPIPaperISexticProj.E0AlgebraicSpecialization
