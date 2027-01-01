import EPIPaperISexticOriginalCobleActualBalancedGammaNamedTwistHorizontalTransition
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaOldAxisHorizontal
import EPIActualNativeSingleFrameSectionMapGlue

/-! The original named O_Gamma(4) map into the actual old conormal
line. Glue the same selected original p(L) finite and p(M') reciprocal
sections with their verified y^4 transition. This is a genuine
native module map on the original Gamma and keeps the exact row
basis, not merely an equality of line-bundle degrees. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeSingleFrameSectionMapGlue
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
private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev L := originalCobleActualBalancedGammaNamedLine K 4
private abbrev Z := originalCobleActualBalancedGammaAxisOpen K
private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : A₀ K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : A₀ K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : A₀ K) (r : Q K A) (s : P K A r)
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev W := (c K)⁻¹ᵁ (U K A).val
private abbrev l (b : Bool) := originalCobleActualBalancedGammaNamedAxisSection K 4 b
private abbrev t (b : Bool) :=
  originalCobleDVRSecondActualBalancedGammaOldAxisSection K A r s b

private abbrev Z' (b : ULift.{u} Bool) := Z K b.down

private theorem cov : (⨆ b : ULift.{u} Bool,Z' K b)=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp
    ((original_Coble_actual_balanced_Gamma_axis_cover K).ge (Opens.mem_top x))
  exact Opens.mem_iSup.mpr ⟨ULift.up b,hb⟩

private def F : NativeCoverFrames (Z' K) (L K) where
  frame b := l K b.down
  basis b V h := original_Coble_actual_balanced_Gamma_named_axis_basis K 4 b.down V h

private theorem reverse_smul {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]
    (u : Rˣ) (a b : N) (h : b=(u:R) • a) : a=(↑u⁻¹:R) • b := by
  calc
    a = (1:R) • a := (one_smul R a).symm
    _ = ((↑u⁻¹:R)*(u:R)) • a := congrArg (· • a) (Units.inv_mul u).symm
    _ = (↑u⁻¹:R) • ((u:R) • a) := mul_smul _ _ _
    _ = (↑u⁻¹:R) • b := congrArg ((↑u⁻¹:R) • ·) h.symm

private theorem overlap_values_from_equal_open {X : Scheme.{u}} {M N : X.Modules}
    {C₀ C₁ W : X.Opens} (hW : W=C₀⊓C₁)
    (a₀ : Γ(M,C₀)) (a₁ : Γ(M,C₁)) (b₀ : Γ(N,C₀)) (b₁ : Γ(N,C₁))
    (u : Γ(X,W))
    (h₀ : M.presheaf.map (homOfLE (hW.le.trans inf_le_right)).op a₁ =
      u • M.presheaf.map (homOfLE (hW.le.trans inf_le_left)).op a₀)
    (h₁ : N.presheaf.map (homOfLE (hW.le.trans inf_le_right)).op b₁ =
      u • N.presheaf.map (homOfLE (hW.le.trans inf_le_left)).op b₀) :
    ∃ u' : Γ(X,C₀⊓C₁),
      M.presheaf.map (homOfLE (inf_le_right : C₀⊓C₁≤C₁)).op a₁ =
        u' • M.presheaf.map (homOfLE (inf_le_left : C₀⊓C₁≤C₀)).op a₀ ∧
      N.presheaf.map (homOfLE (inf_le_right : C₀⊓C₁≤C₁)).op b₁ =
        u' • N.presheaf.map (homOfLE (inf_le_left : C₀⊓C₁≤C₀)).op b₀ := by
  subst W
  exact ⟨u,h₀,h₁⟩

set_option maxRecDepth 1600 in
private theorem actual_matching_old_transitions :
    SameNativeSectionTransitions (F K) (fun b : ULift.{u} Bool => t K A r s b.down) := by
  have hW : W K A=Z K true⊓Z K false :=
    original_Coble_DVR_second_actual_GammaA_full_binary_axis_overlap K A r
  let u := (originalCobleActualBalancedGammaNativeYUnit K A r)^4
  have hu : (u:Γ(G K,W K A)) =
      ((c K).app (U K A).val (originalCobleDVRActualGammaAFrameUnitSection K A A.y))^4 :=
    (Units.val_pow_eq_pow_val _ _).trans (congrArg (·^4)
      (original_Coble_actual_balanced_Gamma_native_Y_unit_value K A r))
  let hX : W K A≤Z K true := hW.le.trans inf_le_left
  let hZ : W K A≤Z K false := hW.le.trans inf_le_right
  have hL : (L K).presheaf.map (homOfLE hX).op (l K true) =
      (u:Γ(G K,W K A)) • (L K).presheaf.map (homOfLE hZ).op (l K false) :=
    (original_Coble_actual_balanced_Gamma_named_axis_transition K A r 4).trans
      (congrArg (fun y : Γ(G K,W K A) => y • (L K).presheaf.map (homOfLE hZ).op (l K false)) hu.symm)
  have hM : (N K).presheaf.map (homOfLE hX).op (t K A r s true) =
      (u:Γ(G K,W K A)) • (N K).presheaf.map (homOfLE hZ).op (t K A r s false) :=
    (original_Coble_DVR_second_actual_balanced_Gamma_old_axis_horizontal K A r s).trans
      (congrArg (fun y : Γ(G K,W K A) => y •
        (N K).presheaf.map (homOfLE hZ).op (t K A r s false)) hu.symm)
  rintro ⟨b₀⟩ ⟨b₁⟩
  cases b₀ <;> cases b₁
  · exact ⟨1,(one_smul _ _).symm,(one_smul _ _).symm⟩
  · exact overlap_values_from_equal_open (X := G K) (M := L K) (N := N K)
      (C₀ := Z K false) (C₁ := Z K true) (W := W K A) (hW.trans (inf_comm _ _))
      (l K false) (l K true) (t K A r s false) (t K A r s true) (u:Γ(G K,W K A)) hL hM
  · exact overlap_values_from_equal_open (X := G K) (M := L K) (N := N K)
      (C₀ := Z K true) (C₁ := Z K false) (W := W K A) hW (l K true) (l K false)
      (t K A r s true) (t K A r s false) (↑u⁻¹:Γ(G K,W K A))
      (reverse_smul u _ _ hL) (reverse_smul u _ _ hM)
  · exact ⟨1,(one_smul _ _).symm,(one_smul _ _).symm⟩

def originalCobleDVRSecondActualBalancedGammaOldLineMap :
    L K⟶N K :=
  globalFrameSectionMap (F K) (fun b : ULift.{u} Bool => t K A r s b.down)
    (cov K)
    (actual_matching_old_transitions K A r s)

set_option maxRecDepth 1600 in
theorem original_Coble_DVR_second_actual_balanced_Gamma_old_line_map_on_chart
    (b : Bool) (V : (G K).Opens) (h : V≤Z K b) (a : Γ(G K,V)) :
    (originalCobleDVRSecondActualBalancedGammaOldLineMap K A r s).app V
      (a • (L K).presheaf.map (homOfLE h).op (l K b)) =
      a • (N K).presheaf.map (homOfLE h).op (t K A r s b) :=
  globalFrameSectionMap_on_chart (X := G K) (ι := ULift.{u} Bool) (C := Z' K)
    (M := L K) (N := N K) (F K) (fun b : ULift.{u} Bool => t K A r s b.down)
    (cov K)
    (actual_matching_old_transitions K A r s) (ULift.up b) V h a

end EPIPaperISexticProj.E0AlgebraicSpecialization
