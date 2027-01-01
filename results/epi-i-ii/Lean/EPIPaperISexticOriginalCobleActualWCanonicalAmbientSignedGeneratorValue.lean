import EPIPaperISexticOriginalCobleDVRSecondWCanonicalAmbientPhysicalFrameReadback
import EPIPaperISexticOriginalCobleDVRActualGammaAWholeEulerCochain

/-! The canonical ambient frame itself reads to the literal signed
Z generator on every genuine smaller binary open. This is independent
of the raw generator and the structural plane scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev P (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K (v K) d q
private abbrev S (d q : ℕ) := (pullback (w K)).obj ((pullback (i K)).obj (P K d q))
private abbrev n (d q : ℕ) : ℤ := ((6*d : ℕ) : ℤ) - ((40*q : ℕ) : ℤ)
private abbrev Z (K : Type u) [Field K] := (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
private abbrev hZ (K : Type u) [Field K] := originalCobleDVRSecondWBinaryLiteralDegreeOne K 1
theorem original_Coble_actual_W_canonical_ambient_signed_generator_value
    (d q : ℕ) (U : (Proj (grade K)).Opens)
    (hU : U ≤ Proj.basicOpen (grade K) (Z K))
    (T : (W K).Opens) (hT : T ≤ b K ⁻¹ᵁ U) :
    let E := originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q
    let L := Proj.twistingSheaf (grade K) (n d q)
    let hTZ := hT.trans ((b K).preimage_mono hU)
    let B := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K (v K) d q 1 T hTZ
    E.hom.app T (ambientCompatibleFrameSection (S K d q) T B) =
      actualNativePullSectionLE (b K) L U T hT
        (Proj.twistingSheaf.epiThinChartGenerator (n d q) (Z K) (hZ K) U hU) := by
  let E := originalCobleDVRSecondWNativeAmbientSignedIso K (v K) d q
  let L := Proj.twistingSheaf (grade K) (n d q)
  let hTZ : T ≤ b K ⁻¹ᵁ Proj.basicOpen (grade K) (Z K) :=
    hT.trans ((b K).preimage_mono hU)
  let B := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K (v K) d q 1 T hTZ
  let zZ := Proj.twistingSheaf.epiThinChartGenerator (n d q) (Z K) (hZ K)
    (Proj.basicOpen (grade K) (Z K)) le_rfl
  let zU := Proj.twistingSheaf.epiThinChartGenerator (n d q) (Z K) (hZ K) U hU
  let s : Γ((pullback (b K)).obj L,T) := actualNativePullSectionLE (b K) L U T hT zU
  have hRes := actualNativePullSectionLE_restrict_target (b K) L hU T hT zZ
  rw [Proj.twistingSheaf.res_epiThinChartGenerator] at hRes
  have hB : ambientCompatibleFrameSection (S K d q) T B = E.inv.app T s :=
    (actual_signed_Proj_compared_pulled_frame_ambient_section_on_subopen (grade K)
      (b K) (n d q) (S K d q) E (hZ K)
      (Proj.basicOpen (grade K) (Z K)) le_rfl T hTZ).trans
      (congrArg (E.inv.app T).hom hRes.symm)
  exact (congrArg (E.hom.app T).hom hB).trans
      (congrArg (fun m : (pullback (b K)).obj L ⟶ (pullback (b K)).obj L => m.app T s) E.inv_hom_id)

end EPIPaperISexticProj.E0AlgebraicSpecialization
