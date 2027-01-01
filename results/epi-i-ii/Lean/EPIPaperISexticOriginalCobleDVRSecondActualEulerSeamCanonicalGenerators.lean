import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamFourGenerators
import EPIActualSpecOpenFactorCoefficient
import EPIActualNativePulledIdealGeneratorFrameBasis

/-! The same four seam generators in the actual named Euler opens
(not a new copy of their affine charts), with the actual section of
the included ideal module and the literal native readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart Scheme.IdealSheafData Scheme.Modules
open EPI.ActualAffineOpenSpecRingRead EPI.ActualSpecOpenFactorCoefficient
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualIdealRegularFrame
open EPI.ActualOpenDualFrame EPI.ActualNativePulledIdealGeneratorFrameBasis
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev D := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev C (i j : Fin 2) := originalActualEulerSeamCellOpen K i j
private abbrev c (i j : Fin 2) := originalCobleDVRSecondActualEulerPolynomialCell K i j
private abbrev B := CommRingCat.of ((K[X])[X])
private abbrev P (i j : Fin 2) := originalCobleDVRSecondActualEulerSeamPolynomial K i j
private abbrev E (i j : Fin 2) := originalActualEulerSeamCellChart K i j
private theorem hU (i j : Fin 2) : (c K i j).opensRange=C K i j :=
  original_actual_Euler_seam_cell_range K i j
private theorem hTop (i j : Fin 2) : (⊤ : (Spec (B K)).Opens)≤(c K i j)⁻¹ᵁ C K i j :=
  by
    rw [← hU K i j]
    exact (c K i j).preimage_opensRange.ge

abbrev originalActualEulerSeamCanonicalAffine (i j : Fin 2) : (W K).affineOpens :=
  ⟨C K i j,(hU K i j) ▸ isAffineOpen_opensRange (c K i j)⟩
private abbrev A (i j : Fin 2) := originalActualEulerSeamCanonicalAffine K i j
private abbrev R (i j : Fin 2) := actualAffineOpenSpecRead (c K i j) (C K i j) (hU K i j) (hTop K i j)
abbrev originalActualEulerSeamCanonicalGenerator (i j : Fin 2) : Γ(W K,C K i j) :=
  (R K i j).symm (P K i j)
private abbrev g (i j : Fin 2) := originalActualEulerSeamCanonicalGenerator K i j
theorem original_actual_Euler_seam_canonical_generator_principal (i j : Fin 2) :
    (D K).ideal (A K i j)=Ideal.span (Set.singleton (g K i j)) :=
  actual_affine_open_ideal_span_from_native_Spec (c K i j) (A K i j) (hU K i j) (hTop K i j)
    (D K) (P K i j) (originalCobleDVRSecondActualEulerSeamPolynomial_comap K i j)

theorem original_actual_Euler_seam_canonical_generator_regular (i j : Fin 2) :
    IsRegular (g K i j) := by
  let e := R K i j
  have hR := originalCobleDVRSecondActualEulerSeamPolynomial_regular K i j
  apply (Commute.isRegular_iff (fun b => mul_comm (g K i j) b)).mpr
  intro a b h
  apply e.injective
  apply hR.left
  have hE : e (g K i j)=P K i j := e.apply_symm_apply _
  simpa only [map_mul,hE] using congrArg e h

theorem original_actual_Euler_seam_canonical_generator_read (i j : Fin 2) :
    affineChartGlobalCoordinates (E K i j) ((C K i j).topIso.inv (g K i j))=P K i j := by
  let u := C K i j
  let a := c K i j
  let f := (E K i j).inv
  have h : f≫u.ι=Spec.map (𝟙 (B K))≫a :=
    (original_actual_Euler_seam_CellChart_over_W K i j).trans
      ((congrArg (·≫a) (Spec.map_id (B K))).trans (Category.id_comp a)).symm
  exact (actual_Spec_open_factor_coefficient u a (𝟙 (B K)) f (hTop K i j) h (g K i j)).trans
    ((R K i j).apply_symm_apply (P K i j))

def originalActualEulerSeamCanonicalIdealFrame (i j : Fin 2) :
    SheafOfModules.unit (C K i j).toScheme.ringCatSheaf ≅ (D K).sheaf.restrict (C K i j).ι :=
  generatorOpenIso (D K) (A K i j) (g K i j)
    (original_actual_Euler_seam_canonical_generator_regular K i j).left
    (original_actual_Euler_seam_canonical_generator_principal K i j) (C K i j) le_rfl

theorem original_actual_Euler_seam_ideal_frame_inclusion (i j : Fin 2) :
    (D K).sheafι.app (C K i j)
      (ambientCompatibleFrameSection (D K).sheaf (C K i j)
        (originalActualEulerSeamCanonicalIdealFrame K i j)) = g K i j :=
  (congrArg ((D K).sheafι.app (C K i j))
    (actual_native_generatorOpenIso_ambient_section_eq (D K) (A K i j) (g K i j)
      (original_actual_Euler_seam_canonical_generator_regular K i j).left
      (original_actual_Euler_seam_canonical_generator_principal K i j))).trans
    ((D K).sheafι_app_sectionMk _ _)

end EPIPaperISexticProj.E0AlgebraicSpecialization
