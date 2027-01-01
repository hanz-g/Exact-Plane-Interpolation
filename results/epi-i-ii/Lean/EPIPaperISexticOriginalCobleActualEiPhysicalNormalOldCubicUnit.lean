import EPIPaperISexticOriginalCobleActualEiPhysicalNormalLocalOperands

/-! The chosen original cubic is a unit on precisely the actual old
cofinal open in its cubic contact neighbourhood. No normal iso. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev S₂ := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev T := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K (A₀ K) (Q K))
private abbrev j := originalCobleDVRSecondActualOldAmbientInclusion K (v K)
private abbrev π := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev α := originalCobleDVRActualGammaAFrameUnitSection K (A₀ K) (A₀ K).α
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K (v K) i
private abbrev V (i : Fin 10) (r : C K i) := j K ⁻¹ᵁ r.A.val
private abbrev hR (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K).val) :=
  original_coble_actual_Ei_physical_normal_first_open K i r hT
private abbrev hP (i : Fin 10) (r : C K i) (hT : r.A.val≤(T K).val) :=
  (original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K) r.A.val (hR K i r hT)).trans
    (originalCobleDVRActualGammaAOldImageInPlaneFrame K (A₀ K))

def originalCobleActualEiPhysicalNormalOldCubic
    (i : Fin 10) (c : planeGrade K 3) (r : C K i) (hT : r.A.val≤(T K).val) : Γ(S K,V K i r) :=
  originalCobleOldPulledCubicCoefficient K c 0 (V K i r) (hP K i r hT)

theorem original_coble_actual_Ei_physical_normal_old_cubic_isUnit
    (i : Fin 10) (c : planeGrade K 3) (r : C K i) (hT : r.A.val≤(T K).val)
    (hOld : V K i r≤originalCobleOldEiCubicContactNeighbourhood K i c) :
    IsUnit (originalCobleActualEiPhysicalNormalOldCubic K i c r hT) :=
  original_coble_old_Ei_cubic_contact_neighbourhood_coeff_unit K i c (V K i r) hOld (hP K i r hT)

end EPIPaperISexticProj.E0AlgebraicSpecialization
