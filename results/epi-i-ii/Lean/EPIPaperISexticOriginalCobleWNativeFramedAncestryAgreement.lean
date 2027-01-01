import EPIPaperISexticOriginalCobleWChosenNativeRowFrameCover
import EPIPaperISexticOriginalCobleWPhysicalFramePointRefinement
import EPIPaperISexticOriginalCobleWNativePhysicalCellSameAxisCommonAffine
import EPIPaperISexticOriginalCobleDVRSecondNativeAffineRestrictionComp

/-! Retain actual row ancestry through both physical frame refinements.
A common restricted conormal equality of the genuine ancestors
implies same-cell frame agreement at every actual intersection point.
No projected frame, index, or ambient frame is chosen afresh. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev R := OriginalCobleWNativeChosenRow K v
private abbrev J (T : R K v) := OriginalCobleWNativeChosenRowFramedRefinement K v T d
private abbrev ρ {U V : (F K v).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K v h).hom
private abbrev A (p : Cell.{u}) (T : R K v) (S : J K v d T) :=
  originalCobleWNativeChosenRowFramedCellData K v p_z d p T S
private abbrev e (p : Cell.{u}) (T : R K v) (S : J K v d T) :=
  originalCobleWNativePhysicalCellFrame K v p_z d p (A K v p_z d p T S)

theorem original_Coble_W_native_framed_ROW_ancestry_restrict
    (T : R K v) (S : J K v d T) (U : (F K v).affineOpens) (h : U≤S.affine) :
    ρ K v h (originalCobleWNativeChosenRowFramedIndex K v S).val=
      ρ K v (h.trans S.smaller) T.index.val :=
  original_Coble_DVR_second_affine_restriction_comp_apply K v S.smaller h T.index.val

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_same_cell_frames_agree_from_ancestral_conormal
    (p : Cell.{u}) (T₀ T₁ : R K v) (S₀ : J K v d T₀) (S₁ : J K v d T₁)
    (x : W K v) (hx : x∈(A K v p_z d p T₀ S₀).physical⊓(A K v p_z d p T₁ S₁).physical)
    (hRows : ∀ (U : (F K v).affineOpens) (h₀ : U≤T₀.affine) (h₁ : U≤T₁.affine),
      ρ K v h₁ T₁.index.val-ρ K v h₀ T₀.index.val∈(I K v U)^2) :
    ∃ (V : (W K v).Opens) (h₀ : V≤(A K v p_z d p T₀ S₀).physical)
      (h₁ : V≤(A K v p_z d p T₁ S₁).physical), x∈V ∧
      restrictNativeFrame (B K v d) (homOfLE h₀) (e K v p_z d p T₀ S₀) =
      restrictNativeFrame (B K v d) (homOfLE h₁) (e K v p_z d p T₁ S₁) := by
  let A₀ := A K v p_z d p T₀ S₀
  let A₁ := A K v p_z d p T₁ S₁
  obtain ⟨F₀⟩ := original_Coble_W_native_point_refinement_from_actual_frames K v p_z d A₀ A₁ x hx ⊤ trivial
  let U := F₀.affine
  let h₀ : U≤S₀.affine := F₀.le₀
  let h₁ : U≤S₁.affine := F₀.le₁
  have hRes₀ : F₀.r₀.val=ρ K v (h₀.trans S₀.smaller) T₀.index.val :=
    F₀.r₀_eq.symm.trans (original_Coble_W_native_framed_ROW_ancestry_restrict K v d T₀ S₀ U h₀)
  have hRes₁ : F₀.r₁.val=ρ K v (h₁.trans S₁.smaller) T₁.index.val :=
    F₀.r₁_eq.symm.trans (original_Coble_W_native_framed_ROW_ancestry_restrict K v d T₁ S₁ U h₁)
  have h' : F₀.r₁.val-F₀.r₀.val∈(I K v U)^2 :=
    (congrArg (fun z => z∈(I K v U)^2) (congrArg₂ (·-·) hRes₁ hRes₀)).mpr
      (hRows U (h₀.trans S₀.smaller) (h₁.trans S₁.smaller))
  exact ⟨F₀.physical,F₀.in₀,F₀.in₁,F₀.mem,
    original_Coble_W_same_cell_frame_equality_on_common_native_affine K v p_z d p A₀ A₁
      U F₀.le₀ F₀.le₁ F₀.r₀ F₀.r₁ F₀.r₀_eq F₀.r₁_eq F₀.domain h'
      F₀.physical F₀.in₀ F₀.in₁ F₀.inOverlap⟩
end EPIPaperISexticProj.E0AlgebraicSpecialization
