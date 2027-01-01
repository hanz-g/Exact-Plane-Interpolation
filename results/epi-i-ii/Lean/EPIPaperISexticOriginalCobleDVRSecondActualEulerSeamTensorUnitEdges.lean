import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamIdealEdgeScalars
import EPIPaperISexticOriginalCobleWNamedDegreeHorizontalSectionScalar
import EPIPaperISexticOriginalCobleWNamedDegreeVerticalSectionScalar

/-! Pair the actual seam ideal with the true positive named O(2,1).
On each exact horizontal/vertical full overlap the actual seam
frame's inverse scale cancels the named twist scale. No extending
Hom, rank or target model is involved. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CobleSecondBlowupChart Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open OriginalWNativeHomGeometry EPI.SchemeNativeCoverFrameCocycle
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

private theorem pure_balanced {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)
    (r : Γ(X,U)) (sL sR : Γ(M,U)) (tL tR : Γ(N,U))
    (hs : r • sR=sL) (ht : tR=r • tL) :
    pureSection M N U sR tR=pureSection M N U sL tL := by
  calc
    _ = pureSection M N U (1 • sR) (r • tL) :=
      congrArg₂ (pureSection M N U) (one_smul _ _).symm ht
    _ = (1*r) • pureSection M N U sR tL := pureSection_smul_smul M N U 1 r sR tL
    _ = (r*1) • pureSection M N U sR tL := by rw [one_mul,mul_one]
    _ = pureSection M N U (r • sR) (1 • tL) := (pureSection_smul_smul M N U r 1 sR tL).symm
    _ = _ := congrArg₂ (pureSection M N U) hs (one_smul _ _)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := W K (v K)
private abbrev I := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev M := (I K).sheaf
abbrev originalActualEulerSeamPositiveLine : (W₀ K).Modules :=
  originalCobleWNamedBidegreeLine K (v K) (z K) (2 : ℤ) 1
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev T := siteTensor (M K) (L K)
private abbrev U (p : Cell.{u}) := C K (v K) (z K) p
private abbrev A (p : Cell.{u}) :=
  originalActualEulerSeamCanonicalIdealFrame K p.1.down p.2.down
private abbrev B (p : Cell.{u}) :=
  originalCobleWNamedBidegreeCellFrame K (v K) (z K) (2 : ℤ) 1 p.1.down p.2.down
private abbrev e (p : Cell.{u}) :=
  actualNativeOpenTensorPairFrame (M K) (L K) (U K p) (A K p) (B K p)
private abbrev s (p : Cell.{u}) :=
  ambientCompatibleFrameSection (M K) (U K p) (A K p)
private abbrev t (p : Cell.{u}) :=
  ambientCompatibleFrameSection (L K) (U K p) (B K p)

def originalActualEulerSeamTensorFrames : NativeCoverFrames (U K) (T K) where
  frame p := ambientCompatibleFrameSection (T K) (U K p) (e K p)
  basis p := ambientCompatibleFrameSection_bijective (T K) (U K p) (e K p)

private abbrev F := originalActualEulerSeamTensorFrames K

private theorem tensor_frame_restrict (p : Cell.{u}) {V : (W₀ K).Opens} (hV : V≤U K p) :
    (F K).on p V hV = pureSection (M K) (L K) V
      ((M K).presheaf.map (homOfLE hV).op (s K p))
      ((L K).presheaf.map (homOfLE hV).op (t K p)) := by
  change (T K).presheaf.map (homOfLE hV).op
    (ambientCompatibleFrameSection (T K) (U K p) (e K p)) = _
  exact (congrArg ((T K).presheaf.map (homOfLE hV).op).hom
    (actual_native_open_tensor_pair_frame_is_pure (M K) (L K) (U K p) (A K p) (B K p))).trans
      (pureSection_restrict (M K) (L K) (homOfLE hV) (s K p) (t K p))

private theorem balanced_frame_edge (p q : Cell.{u}) {V : (W₀ K).Opens}
    (h₀ : V≤U K p) (h₁ : V≤U K q) (r : Γ(W₀ K,V))
    (hs : r • (M K).presheaf.map (homOfLE h₁).op (s K q)=
      (M K).presheaf.map (homOfLE h₀).op (s K p))
    (ht : (L K).presheaf.map (homOfLE h₁).op (t K q)=
      r • (L K).presheaf.map (homOfLE h₀).op (t K p)) :
    (F K).on q V h₁=(F K).on p V h₀ := by
  exact (tensor_frame_restrict K q h₁).trans
    ((pure_balanced (M K) (L K) V r _ _ _ _ hs ht).trans
      (tensor_frame_restrict K p h₀).symm)

set_option maxRecDepth 1600 in
theorem original_actual_Euler_seam_tensor_horizontal (i j : Fin 2) :
    let p : Cell.{u} := (⟨i⟩,⟨j⟩)
    let q : Cell.{u} := (⟨i.rev⟩,⟨j⟩)
    let V := U K p⊓U K q
    (F K).on q V inf_le_right=(F K).on p V inf_le_left := by
  let p : Cell.{u} := (⟨i⟩,⟨j⟩)
  let q : Cell.{u} := (⟨i.rev⟩,⟨j⟩)
  let V := U K p⊓U K q
  let r := originalActualEulerSeamHorizontalScalar K i j
  have hs : r • (M K).presheaf.map (homOfLE (show V≤U K q from inf_le_right)).op (s K q)=
      (M K).presheaf.map (homOfLE (show V≤U K p from inf_le_left)).op (s K p) :=
    original_actual_Euler_seam_ideal_frame_horizontal K i j
  have ht : (L K).presheaf.map (homOfLE (show V≤U K q from inf_le_right)).op (t K q)=
      r • (L K).presheaf.map (homOfLE (show V≤U K p from inf_le_left)).op (t K p) :=
    original_Coble_W_named_degree_horizontal_section_scalar K (v K) (z K) (2 : ℤ) 1 ⟨i⟩ ⟨i.rev⟩ ⟨j⟩
  exact balanced_frame_edge K p q inf_le_left inf_le_right r hs ht

set_option maxRecDepth 1600 in
theorem original_actual_Euler_seam_tensor_vertical (i j : Fin 2) :
    let p : Cell.{u} := (⟨i⟩,⟨j⟩)
    let q : Cell.{u} := (⟨i⟩,⟨j.rev⟩)
    let V := U K p⊓U K q
    (F K).on q V inf_le_right=(F K).on p V inf_le_left := by
  let p : Cell.{u} := (⟨i⟩,⟨j⟩)
  let q : Cell.{u} := (⟨i⟩,⟨j.rev⟩)
  let V := U K p⊓U K q
  let r := originalActualEulerSeamVerticalScalar K i j
  have hs : r • (M K).presheaf.map (homOfLE (show V≤U K q from inf_le_right)).op (s K q)=
      (M K).presheaf.map (homOfLE (show V≤U K p from inf_le_left)).op (s K p) :=
    original_actual_Euler_seam_ideal_frame_vertical K i j
  have ht : (L K).presheaf.map (homOfLE (show V≤U K q from inf_le_right)).op (t K q)=
      r • (L K).presheaf.map (homOfLE (show V≤U K p from inf_le_left)).op (t K p) :=
    original_Coble_W_named_degree_vertical_section_scalar K (v K) (z K) (2 : ℤ) 1 ⟨i⟩ ⟨j⟩ ⟨j.rev⟩
  exact balanced_frame_edge K p q inf_le_left inf_le_right r hs ht

end EPIPaperISexticProj.E0AlgebraicSpecialization
