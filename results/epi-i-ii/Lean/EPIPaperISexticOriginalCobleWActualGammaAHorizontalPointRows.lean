import EPIPaperISexticOriginalCobleWActualEulerNativeRowChoice
import EPIPaperISexticOriginalCobleDVRSecondWLocalNativeEulerRowGlobalPoint
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerLocalCompatibility
import EPIPaperISexticOriginalCobleDVRActualGammaAWholeEulerAgreement

/-! A genuine W point over the actual original Γ_A admits BOTH
specified finite Q and reciprocal P native denominator rows for
the same vertical Euler index. Keep these exact ancestors rather
than an unlabelled existence of some local row. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev AChart := originalCobleGammaConormalAChart K
private abbrev j (U : (originalCobleDVRFirstGlued K (v K)).affineOpens) :=
  originalCobleDVRSecondCenterAffineChart K (v K) U
private abbrev Z (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev PA (A : D K) (Q₀ : Q K A) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) Q₀.t Q₀.s Q₀.R 1 0
    (originalCobleDVRActualGammaAFiniteEulerDelta K A) false
private abbrev PR (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) :=
  originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) Q₀.t P₀.s P₀.R 1 0
    (originalCobleDVRActualGammaAReciprocalEulerDelta K A) true
private abbrev N (A : D K) (s : actualReesIndex ((originalCobleDVRSecondCenter K (v K)).ideal (U K A))) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) s).val

private theorem finite_row_nonempty (A : D K) (Q₀ : Q K A) (i : Fin 2) :
    Nonempty (OriginalCobleWActualGammaARow K A Q₀ i) := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_GammaA_actual_finite_normalized_native_rows K A Q₀
  fin_cases i
  · exact h₀
  · exact h₁

private theorem reciprocal_row_nonempty (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (i : Fin 2) :
    Nonempty (OriginalCobleWActualGammaAReciprocalRow K A Q₀ P₀ i) := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_GammaA_actual_reciprocal_normalized_native_rows K A Q₀ P₀
  fin_cases i
  · exact h₀
  · exact h₁

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_horizontal_point_both_native_rows
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K ⟶ Proj (grade K))
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A Q₀)
    (i : Fin 2) (x : W K) (hx : p_z x∈Z K i) (hBase : q K x∈Set.range (AChart K)) :
    ∃ (R₀ : OriginalCobleWActualGammaARow K A Q₀ i) (R₁ : OriginalCobleWActualGammaAReciprocalRow K A Q₀ P₀ i),
      f K x∈N K A R₀.index ∧ f K x∈N K A R₁.index := by
  obtain ⟨y,hy⟩ := hBase
  have hb : j K (U K A) (Q₀.e.hom y)=q K x :=
    (Scheme.Hom.comp_apply Q₀.e.hom (j K (U K A)) y).symm.trans
      ((congrArg (fun z => z y) Q₀.he).trans hy)
  have hFin : pullback.snd (j K (U K A)) (q K)≫p_z=PA K A Q₀ :=
    (original_Coble_DVR_actual_GammaA_local_Euler_compatibility K A Q₀ p_z hA).trans
      (original_Coble_DVR_GammaA_finite_axis_normalizer_is_actual_local K A Q₀).symm
  have hRec := hA.trans (originalCobleDVRActualGammaA_whole_finite_reciprocal_Euler_agree K A Q₀ P₀)
  have hInf : pullback.snd (j K (U K A)) (q K)≫p_z=PR K A Q₀ P₀ :=
    (original_Coble_DVR_actual_GammaA_local_reciprocal_Euler_compatibility K A Q₀ P₀ p_z hRec).trans
      (original_Coble_W_reciprocal_axis_projection_is_local_one_zero K (v K) (U K A) Q₀.t P₀.s P₀.R
        (originalCobleDVRActualGammaAReciprocalEulerDelta K A)).symm
  obtain ⟨R₀⟩ := finite_row_nonempty K A Q₀ i
  obtain ⟨R₁⟩ := reciprocal_row_nonempty K A Q₀ P₀ i
  exact ⟨R₀,R₁,
    original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K) (U K A) Q₀.t Q₀.s
      (PA K A Q₀) p_z hFin i _ _ R₀ x hx ⟨Q₀.e.hom y,hb⟩,
    original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K) (U K A) Q₀.t P₀.s
      (PR K A Q₀ P₀) p_z hInf i _ _ R₁ x hx ⟨Q₀.e.hom y,hb⟩⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
