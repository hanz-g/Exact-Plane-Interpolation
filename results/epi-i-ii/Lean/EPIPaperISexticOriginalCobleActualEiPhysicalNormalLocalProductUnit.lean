import EPIPaperISexticOriginalCobleActualEiPhysicalNormalOldAlphaUnit
import EPIPaperISexticOriginalCobleActualEiPhysicalNormalOldCubicUnit

/-! The old scalar unit is chosen directly by its literal included
value α*C². Any tensor/frame witness with that value is this SAME unit.
This avoids specializing or unfolding the large held normal theorem. -/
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

def originalCobleActualEiPhysicalNormalLocalProductUnit
    (i : Fin 10) (c : planeGrade K 3) (r : C K i) (hT : r.A.val≤(T K).val)
    (hOld : V K i r≤originalCobleOldEiCubicContactNeighbourhood K i c) : (Γ(S K,V K i r))ˣ :=
  ((original_coble_actual_Ei_physical_normal_old_alpha_isUnit K i r hT).mul ((original_coble_actual_Ei_physical_normal_old_cubic_isUnit K i c r hT hOld).pow 2)).unit

theorem original_coble_actual_Ei_physical_normal_local_product_unit_value
    (i : Fin 10) (c : planeGrade K 3) (r : C K i) (hT : r.A.val≤(T K).val)
    (hOld : V K i r≤originalCobleOldEiCubicContactNeighbourhood K i c) :
    (↑(originalCobleActualEiPhysicalNormalLocalProductUnit K i c r hT hOld) : Γ(S K,V K i r))=
      originalCobleActualEiPhysicalNormalOldAlpha K i r hT*(originalCobleActualEiPhysicalNormalOldCubic K i c r hT)^2 :=
  ((original_coble_actual_Ei_physical_normal_old_alpha_isUnit K i r hT).mul ((original_coble_actual_Ei_physical_normal_old_cubic_isUnit K i c r hT hOld).pow 2)).unit_spec

theorem original_coble_actual_Ei_physical_normal_local_product_unit_unique
    (i : Fin 10) (c : planeGrade K 3) (r : C K i) (hT : r.A.val≤(T K).val)
    (hOld : V K i r≤originalCobleOldEiCubicContactNeighbourhood K i c) (b : (Γ(S K,V K i r))ˣ)
    (hb : (↑b : Γ(S K,V K i r))=originalCobleActualEiPhysicalNormalOldAlpha K i r hT*(originalCobleActualEiPhysicalNormalOldCubic K i c r hT)^2) :
    b=originalCobleActualEiPhysicalNormalLocalProductUnit K i c r hT hOld := by
  apply Units.ext
  exact hb.trans (original_coble_actual_Ei_physical_normal_local_product_unit_value K i c r hT hOld).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
