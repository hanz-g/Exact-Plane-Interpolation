import EPIPaperISexticOriginalCobleOldEiCubicContactNeighbourhood
import EPIPaperISexticOriginalCobleActualEiPhysicalCubicCalibrationData
import EPIPaperISexticOriginalCobleActualEiPhysicalContactTopAndResidueAliasesMark

/-! Both actual ordered contacts of the SAME fixed calibrated cubic
    at the original exceptional mark. This is only the native old
    neighbourhood membership, no common G, extending Hom, degree,
    local refinement or paired scalar. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Cubic (i : Fin 10) := OriginalCobleEiPhysicalCubicCalibrationData K (v K) i
private abbrev pt (i : Fin 10) (b : Bool) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)
private abbrev l (i : Fin 10) := CategoryTheory.Limits.pullback.fst
  (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev z₀ : Spec (CommRingCat.of K) := ⟨⊥,Ideal.isPrime_bot⟩

theorem original_coble_actual_Ei_both_ordered_cubic_contacts_mem
    (i : Fin 10) (F : Cubic K i) :
    ∀ b : Bool, l K i (pt K i b (z₀ K))∈originalCobleOldEiCubicContactNeighbourhood K i F.c :=
  fun b => original_coble_old_Ei_cubic_contact_neighbourhood_contains K i F.c
    F.cubic_node_ne F.a F.ha (pt K i b (z₀ K))

end EPIPaperISexticProj.E0AlgebraicSpecialization
