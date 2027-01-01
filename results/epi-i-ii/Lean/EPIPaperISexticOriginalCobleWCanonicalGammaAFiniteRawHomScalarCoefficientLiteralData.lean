import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteRawHomScalarCoefficient

/-! Independent exact original Gamma_A finite Hom coefficient and unit.
    The original explicit literal has the same displayed expressions; its
    elementary named lets v, A₀, Q, U, p₀, z, T₁, f, b, V', and mW are
    represented by independently checked private abbreviations. The two
    coefficient operands and the scalar k use the original actual D and maps.
    The kernel receives the independently reconstructed full original type. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualHorizontalPullbackFrame
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev V' := originalCobleActualGammaABinaryPhysicalOpen K (A₀ K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev u := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K)
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev AS (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))

def stage14CheckedGammaAHomCoefficientAndUnitLiteral (d t : ℕ)
    (x : F K) (hx : x ∈ (U K).val) (hu : IsRegular (u K))
    (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (m : AS K t ⟶ BS K d) : Prop :=
    let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
    let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    let hT' := D.inNative.trans (original_Coble_actual_W_native_arm_over_GammaA_physical K (A₀ K) (Q K).s).2
    let k : Γ(W K,D.physical) :=
      ((originalCobleSecondWToK K (v K)).appLE ⊤ D.physical le_top
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) *
          (b K).appLE (V' K) D.physical hT' (H^d))
    (W K).presheaf.map (homOfLE D.inCell).op
      (ambientNativeHomFrameCoefficient ((AW K).map m) (C K (v K) (z K) p₀)
        (sourceFrame K (v K) (z K) t p₀) (originalCobleWCanonicalActualTargetFrames K d p₀)) =
      (f K).appLE (T₁ K) D.physical D.inNative
        (ambientNativeHomFrameCoefficient m (T₁ K)
          (originalCobleActualSecondRawPhysicalSourceFrame K (A₀ K) hu (Q K).s t)
          (originalCobleActualSecondGammaAFiniteRawTargetFrame K d x hx)) *
      k ∧ IsUnit k


end EPIPaperISexticProj.E0AlgebraicSpecialization
