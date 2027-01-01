import EPIPaperISexticOriginalCobleDVRSecondWCanonicalAmbientPhysicalPairData

/-! Read each field of the fixed actual original W physical pair back
to the chosen original signed chart frame. Separate from its already
packaged transition, so no reconstruction of the large dependent
transition proposition is required. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSignedProjPulledFrames EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev f := originalCobleDVRSecondWToBinaryGamma K v
private abbrev c := originalCobleDVRSecondCentralToGlobal K v
private abbrev w := originalCobleDVRSecondGlobalWToCentral K v
private abbrev MW (d q : ℕ) := (pullback (w K v)).obj
  ((pullback (c K v)).obj (originalCobleDVRSecondExtendingAmbient K v d q))
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev U := Xo K 1 ⊓ Xo K 0
private abbrev hf (i : Fin 2) := originalCobleDVRSecondWBinaryLiteralDegreeOne K i

def originalCobleWCanonicalAmbientFrameOnPhysicalOpen (d q : ℕ) (i : Fin 2)
    (T : (W K v).Opens) (hT : T ≤ (f K v) ⁻¹ᵁ Xo K i) :
    O T.toScheme ≅ (MW K v d q).restrict T.ι :=
  restrictNativeFrame (MW K v d q) (homOfLE hT)
    (originalCobleDVRSecondWNativeSignedAmbientFrame K v d q i (Xo K i) le_rfl)

def originalCobleWCanonicalAmbientXZUnitOnPhysicalOpen (T : (W K v).Opens)
    (hT : T ≤ (f K v) ⁻¹ᵁ U K) : (Γ(T.toScheme,⊤))ˣ :=
  nativeProjectedSignedRatioAtTop (grade K) (f K v) (hf K 1) (hf K 0)
    (U K) inf_le_left inf_le_right T hT

theorem original_Coble_W_physical_ambient_pair_lower_is_original_frame
    (d q : ℕ) (T : (W K v).Opens) (hT : T ≤ (f K v) ⁻¹ᵁ U K) :
    (originalCobleWCanonicalAmbientPhysicalPairData K v d q T hT).lowerFrame =
      originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 1 T
        (hT.trans ((f K v).preimage_mono inf_le_left)) :=
  congrArg (restrictNativeFrame (MW K v d q) (homOfLE (hT.trans ((f K v).preimage_mono inf_le_left))))
    (originalCobleDVRSecondWNativeSignedAmbientFrame_is_actual K v d q 1 (Xo K 1) le_rfl).symm

theorem original_Coble_W_physical_ambient_pair_upper_is_original_frame
    (d q : ℕ) (T : (W K v).Opens) (hT : T ≤ (f K v) ⁻¹ᵁ U K) :
    (originalCobleWCanonicalAmbientPhysicalPairData K v d q T hT).upperFrame =
      originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 0 T
        (hT.trans ((f K v).preimage_mono inf_le_right)) :=
  congrArg (restrictNativeFrame (MW K v d q) (homOfLE (hT.trans ((f K v).preimage_mono inf_le_right))))
    (originalCobleDVRSecondWNativeSignedAmbientFrame_is_actual K v d q 0 (Xo K 0) le_rfl).symm

theorem original_Coble_W_physical_ambient_pair_coordinate_is_actual_XZ
    (d q : ℕ) (T : (W K v).Opens) (hT : T ≤ (f K v) ⁻¹ᵁ U K) :
    (originalCobleWCanonicalAmbientPhysicalPairData K v d q T hT).coordinate =
      originalCobleWCanonicalAmbientXZUnitOnPhysicalOpen K v T hT := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
