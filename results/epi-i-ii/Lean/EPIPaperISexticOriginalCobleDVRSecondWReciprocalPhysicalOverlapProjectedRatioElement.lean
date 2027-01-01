import EPIPaperISexticOriginalCobleDVRSecondWNativeLocalProjectedRatio
import EPIPaperISexticOriginalCobleDVRSecondWReciprocalOverlapLocalEulerArrow
import EPIPaperISexticOriginalCobleDVRSecondWReciprocalEulerCorrectedRow

/-! The reciprocal physical Euler branch reads the actual W closed ratio.
Its native two-row ratio and its local map to the original W are
the exact previously-certified objects. Only true global-to-local
p_z compatibility remains an explicit geometric input. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j (U : (Y K v).affineOpens) := originalCobleDVRSecondCenterAffineChart K v U
private abbrev hW (U : (Y K v).affineOpens) :=
  originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U
private abbrev a (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalFibreChart (I K v U) s ≫ (hW K v U).isoPullback.hom
private abbrev D₀ := Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2))
private abbrev coordinate := Proj.awayToSection (grade K) (MvPolynomial.X (1 : Fin 2))
  (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0)

theorem original_Coble_W_reciprocal_physical_overlap_ratio_element_projected
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : Γ(Y K v,U.val))
    (hRow : δ*s.val-t.val ≠ 0) (p_z : W K v ⟶ Proj (grade K))
    (hLocal : pullback.snd (j K v U) (p K v) ≫ p_z =
      originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R (Ideal.Quotient.mk (I K v U) δ))
    (h₀ : ⊤ ≤ (a K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R
      (Ideal.Quotient.mk (I K v U) δ)) ⁻¹ᵁ D₀ K) :
    let J := I K v U
    let t' := reciprocalEulerNativeRow J s t δ hRow
    let l := originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R (Ideal.Quotient.mk J δ)
    let e := a K v U s ≫ l
    let hArrow := original_Coble_W_reciprocal_overlap_projects_to_actual_local_Euler_arrow K v U t s R δ hRow p_z hLocal
    let hT := original_Coble_W_native_overlap_local_projection_contained K v U s t' p_z e hArrow (D₀ K) h₀
    let T := originalCobleDVRSecondGlobalWToSecond K v ⁻¹ᵁ originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U s t'
    let D := originalCobleWNativeOverlapRatioElementData K v U s t'
    D.closed = T.topIso.inv (p_z.appLE (D₀ K) T hT (coordinate K)) :=
  original_Coble_W_native_ratio_element_reads_same_local_projected_ratio K v U s
    (reciprocalEulerNativeRow (I K v U) s t δ hRow) p_z
    (a K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R (Ideal.Quotient.mk (I K v U) δ))
    (original_Coble_W_reciprocal_overlap_projects_to_actual_local_Euler_arrow K v U t s R δ hRow p_z hLocal)
    (D₀ K) h₀ (coordinate K)
    (original_Coble_W_local_reciprocal_Euler_reads_actual_sheared_row K v U t s R δ hRow h₀)

end EPIPaperISexticProj.E0AlgebraicSpecialization
