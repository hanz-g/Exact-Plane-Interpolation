import EPIPaperISexticOriginalCobleDVRActualGammaAChosenTargetHorizontalRowsRestriction
import EPIPaperISexticOriginalCobleDVRSecondEulerActualRefinementCoefficients
import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPhysicalProductFrame
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev J (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev q (V : (Y K).affineOpens) := Ideal.Quotient.mk (J K V)
private abbrev ρ (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  (originalCobleDVRSecondAffineRestriction K (v K) hV).hom
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V hV
private abbrev τ := originalCobleDVRActualGammaAFrameNativeTau K
private abbrev g (A : D K) := A.α*A.g+A.b*τ K
private abbrev S := Proj (grade K)
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q : R K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q
private abbrev r (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A)
    (z : Y K) (hz : z∈V.val) (t : actualReesIndex (J K (U K A))) :=
  originalCobleDVRSecondNativeRestrictedIndex K (v K) hV z hz t

set_option autoImplicit false
private abbrev t₁ (A : D K) (Q : R K A) :=
  originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q
private abbrev s₀ (A : D K) (Q : R K A) (P₀ : P K A Q) :=
  originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q P₀

private theorem same_affine_restriction (A : D K) (a : Γ(Y K,(U K A).val)) :
    ρ K A (U K A) le_rfl a=a := by
  let i : (U K A).val⟶(U K A).val := homOfLE le_rfl
  have hi : i=𝟙 (U K A).val := Subsingleton.elim _ _
  change (Y K).presheaf.map i.op a=a
  rw [hi]
  exact ConcreteCategory.congr_hom ((Y K).presheaf.map_id (op (U K A).val)) a

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_same_affine_horizontal_rows
    (A : D K) (Q : R K A) (P₀ : P K A Q) :
    let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
    (s₀ K A Q P₀).val-y^2*Q.s.val∈(J K (U K A))^2 ∧
      P₀.s.val-y^2*(t₁ K A Q).val∈(J K (U K A))^2 := by
  obtain ⟨z,hz⟩ := original_coble_actual_GammaA_first_unit_open_has_point K A
  let W := X K 0 ⊓ X K 1
  have hA : Proj.basicOpen (grade K) (formA K)=W :=
    originalCobleGammaBinaryCover_A_overlap K
  have hW : ⊤≤(f K (U K A))⁻¹ᵁ W :=
    (congrArg (fun V => ⊤≤
      (f K (U K A))⁻¹ᵁ V) hA).mp (original_Coble_DVR_GammaA_native_binary_range K A Q)
  have h := original_Coble_DVR_GammaA_chosen_native_target_horizontal_rows_restricted K A Q P₀
    (U K A) le_rfl z hz W hW inf_le_left inf_le_right
  change
    ρ K A (U K A) le_rfl (s₀ K A Q P₀).val-
        (ρ K A (U K A) le_rfl (originalCobleDVRActualGammaAFrameUnitSection K A A.y))^2*
          ρ K A (U K A) le_rfl Q.s.val∈(J K (U K A))^2 ∧
      ρ K A (U K A) le_rfl P₀.s.val-
        (ρ K A (U K A) le_rfl (originalCobleDVRActualGammaAFrameUnitSection K A A.y))^2*
          ρ K A (U K A) le_rfl (t₁ K A Q).val∈(J K (U K A))^2 at h
  let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  let res := ρ K A (U K A) le_rfl
  have hs (a : Γ(Y K,(U K A).val)) : res a=a := same_affine_restriction K A a
  have hEq₀ : res (s₀ K A Q P₀).val-(res y)^2*res Q.s.val=
      (s₀ K A Q P₀).val-y^2*Q.s.val :=
    congrArg₂ (fun a b : Γ(Y K,(U K A).val) => a-b) (hs _)
      (congrArg₂ (·*·) (congrArg (fun z : Γ(Y K,(U K A).val) => z^2) (hs y)) (hs _))
  have hEq₁ : res P₀.s.val-(res y)^2*res (t₁ K A Q).val=
      P₀.s.val-y^2*(t₁ K A Q).val :=
    congrArg₂ (fun a b : Γ(Y K,(U K A).val) => a-b) (hs _)
      (congrArg₂ (·*·) (congrArg (fun z : Γ(Y K,(U K A).val) => z^2) (hs y)) (hs _))
  exact ⟨(congrArg (fun a => a∈(J K (U K A))^2) hEq₀).mp h.1,
    (congrArg (fun a => a∈(J K (U K A))^2) hEq₁).mp h.2⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
