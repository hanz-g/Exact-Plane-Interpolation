import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAxisSectionGlue
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAFullAxisOverlap
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaAYNativeStructureRead
import EPIPaperISexticOriginalCobleWActualGammaAPrescribedNativeRows

/-! Over the FULL actual common binary open of original Gamma, glue
the actual two Euler conormal sections with transition (X/Z)^2. The
literal prescribed native Gamma_A rows are used as reference patches,
so the coframe comparison is the actual verified row-square identity. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K)).obj (I K).sheaf
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : D K) (r : Q K A) (s : P K A r)
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J := (I K).ideal (U K A)
private abbrev W := (c K)⁻¹ᵁ (U K A).val
private abbrev B := Proj.basicOpen (grade K) (formA K)
private abbrev Z (b : Bool) := (E K)⁻¹ᵁ
  Proj.basicOpen (grade K) (MvPolynomial.X (if b then 0 else 1 : Fin 2))
private abbrev F (b : Bool) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaAxisConormalSection K A r s b i
private abbrev row (a : actualReesIndex (J K A)) : Γ(M K,W K A) :=
  originalCobleDVRSecondActualNativeConormalClass K (v K) (U K A) ⟨a.val,a.property.1⟩
private abbrev ybar : Γ(G K,W K A) := (c K).app (U K A).val
  (originalCobleDVRActualGammaAFrameUnitSection K A A.y)

private theorem hInf (r : Q K A) (b : Bool) : W K A≤Z K b := by
  have h : W K A=(Z K true)⊓(Z K false) :=
    original_Coble_DVR_second_actual_GammaA_full_binary_axis_overlap K A r
  cases b
  · exact h.le.trans inf_le_right
  · exact h.le.trans inf_le_left

private abbrev z (b : Bool) (i : Fin 2) : Γ(M K,W K A) :=
  (M K).presheaf.map (homOfLE (hInf K A r b)).op (F K A r s b i)

private abbrev finiteRow (i : Fin 2) : actualReesIndex (J K A) :=
  if i=0 then r.s else originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A r
private abbrev recipRow (i : Fin 2) : actualReesIndex (J K A) :=
  if i=0 then originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A r s else s.s

private theorem finite_reference_read (i : Fin 2) :
    z K A r s false i=row K A (finiteRow K A r i) := by
  obtain ⟨a,b,ha,hb⟩ := original_Coble_W_actual_GammaA_prescribed_finite_rows K A r
  let X : ∀ i : Fin 2, OriginalCobleWActualGammaARow K A r i :=
    Fin.cases (motive := fun j => OriginalCobleWActualGammaARow K A r j) a
      (Fin.cases (motive := fun j : Fin 1 => OriginalCobleWActualGammaARow K A r j.succ) b (fun j => Fin.elim0 j))
  let T : OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s false := .finite rfl X
  have h := original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s T i
  change z K A r s false i=row K A (X i).index at h
  have hI : (X i).index=finiteRow K A r i := by
    fin_cases i
    · exact ha
    · exact hb
  exact h.trans (congrArg (row K A) hI)

private theorem reciprocal_reference_read (i : Fin 2) :
    z K A r s true i=row K A (recipRow K A r s i) := by
  obtain ⟨a,b,ha,hb⟩ := original_Coble_W_actual_GammaA_prescribed_reciprocal_rows K A r s
  let X : ∀ i : Fin 2, OriginalCobleWActualGammaAReciprocalRow K A r s i :=
    Fin.cases (motive := fun j => OriginalCobleWActualGammaAReciprocalRow K A r s j) a
      (Fin.cases (motive := fun j : Fin 1 => OriginalCobleWActualGammaAReciprocalRow K A r s j.succ) b (fun j => Fin.elim0 j))
  let T : OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s true := .reciprocal rfl X
  have h := original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read K A r s T i
  change z K A r s true i=row K A (X i).index at h
  have hI : (X i).index=recipRow K A r s i := by
    fin_cases i
    · exact ha
    · exact hb
  exact h.trans (congrArg (row K A) hI)

theorem original_Coble_DVR_second_actual_balanced_Gamma_axis_horizontal_classes
    (i : Fin 2) : z K A r s true i=(ybar K A)^2 • z K A r s false i := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_second_actual_GammaA_balanced_horizontal_classes K A r s
  have h : row K A (recipRow K A r s i)=(ybar K A)^2 • row K A (finiteRow K A r i) := by
    fin_cases i
    · exact h₀
    · exact h₁
  exact (reciprocal_reference_read K A r s i).trans (h.trans
    (congrArg ((ybar K A)^2 • ·) (finite_reference_read K A r s i).symm))

theorem original_Coble_DVR_second_actual_balanced_Gamma_axis_horizontal_binary_transition
    (i : Fin 2) :
    let hU : W K A≤(E K)⁻¹ᵁ B K :=
      (original_Coble_DVR_second_actual_GammaA_full_binary_open K A r).le
    let hZ : B K≤Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2)) :=
      (show B K=Proj.basicOpen (grade K) (MvPolynomial.X (0 : Fin 2))⊓
        Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2)) from
        originalCobleGammaBinaryCover_A_overlap K).le.trans inf_le_right
    let y := (E K).appLE (B K) (W K A) hU
      (originalCobleGammaBinaryHomogeneousCoeff K 1 1 (MvPolynomial.X (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X K (0 : Fin 2)) (B K) hZ)
    z K A r s true i=y^2 • z K A r s false i := by
  intro hU hZ y
  have hy : ybar K A=y := original_Coble_DVR_second_actual_GammaA_native_y_structure_read K A r
  exact (original_Coble_DVR_second_actual_balanced_Gamma_axis_horizontal_classes K A r s i).trans
    (congrArg (fun a : Γ(G K,W K A) => a^2 • z K A r s false i) hy)

end EPIPaperISexticProj.E0AlgebraicSpecialization
