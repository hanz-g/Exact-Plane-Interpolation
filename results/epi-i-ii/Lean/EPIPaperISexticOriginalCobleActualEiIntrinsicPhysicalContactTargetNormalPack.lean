import EPIPaperISexticOriginalCobleActualEiPhysicalContactTargetNormalFieldValues
import EPIPaperISexticOriginalCobleActualEiPhysicalExtendingCalibrationData

/-! The actual single-contact target/normal scalar package. Use
    one genuine prescribed contact, one fixed extending record and
    one fixed cubic normal packet. The denominator proof belongs
    to this actual refinement. There is no top symbol, Hom coefficient
    family or second contact to elaborate here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeLaurentChartReadback
open EPIPaperI.CobleWBranchSeries EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev hT₁ : (T K).val≤T₁ K :=
  (originalCobleDVRSecondGlobalPrincipalOpen_is_degreeOne_range K (v K) (U K) (Q K).s).ge
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K (v K) i
private abbrev BS (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev pCell : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t pCell
private abbrev C (i : Fin 10) (d t : ℕ) (b : Bool) :=
  originalCobleActualEulerPrescribedContactRefinement K d t (P₀ K d t) b i
private abbrev idx (b : Bool) (i : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
private abbrev a (b : Bool) (i : Fin 10) := originalCobleEulerAllBranchParameter K (idx b i)
private abbrev pt (b : Bool) (i : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (idx b i)

noncomputable def actual_original_Ei_intrinsic_contact_target_normal_pack
    (G : OriginalCobleActualEulerPhysicalCommonData K) (i : Fin 10)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i) (d t : ℕ)
    (e : OriginalCobleEiPhysicalExtendingCalibrationData K i d t)
    (b : Bool) (r : C K i d t b)
    (hOld : j K ⁻¹ᵁ r.r.chart.A.val≤originalCobleOldEiCubicContactNeighbourhood K i F.c)
    (hr : r.r.chart.radius=(S₂ K).presheaf.map (homOfLE r.leT).op G.radius)
    (hw : r.r.chart.oldEquation=(S₂ K).presheaf.map (homOfLE r.leT).op G.oldEquation)
    (hb : r.r.targetFrame=nativeDirectSubopenFrame (r.leT.trans (hT₁ K)) (BS K d)
      (originalCobleActualSecondGammaAFiniteRawTargetFrame K d G.x G.hx))
    (hV : (⊤ : (Spec (CommRingCat.of K)).Opens)≤(pt K b i)⁻¹ᵁ (f K i ⁻¹ᵁ r.r.chart.A.val)) :=
  let hD : branchPointEval K (a K b i) r.data.d≠0 :=
    (original_coble_branch_field_point_mem_basicOpen_iff K (a K b i)
      (⟨⊥,Ideal.isPrime_bot⟩ : Spec (CommRingCat.of K)) r.data.d).mp r.data.contains
  Classical.indefiniteDescription _
    (original_coble_actual_Ei_physical_contact_target_normal_field_values
      K G i F d t e.targetOld e.sexticIso e.sextic_inclusion e.planeFactor e.plane_over
      b r hOld hr hw hb hD hV)

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
