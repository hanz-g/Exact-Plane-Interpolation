import EPIPaperISexticOriginalCobleWActualReferenceVerticalWitness
import EPIPaperISexticOriginalCobleWActualGammaAPrescribedNativeRows
import EPIPaperISexticOriginalCobleWNonemptyOpenMeetsGammaA
import EPIPaperISexticOriginalCobleDVRFirstCanonicalUnitCutAmbientFrame
import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalNativeProjectedRatio

/-! The actual global Euler ruling is now a strict original map.
Use its genuine chosen Gamma_A finite/reciprocal pair and one point
on each nonempty actual vertical edge. This gives the same native
reference scalar without requiring any new off-A chart ratio. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open AlgebraicGeometry.Scheme.Modules EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q₀ := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev P₀ := originalCobleDVRActualEulerChosenReciprocalOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev g := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev I := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev N (r : actualReesIndex (I K)) := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) r).val
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)
private abbrev c (a b : Fin 2) : Cell.{u} := (ULift.up a,ULift.up b)
private abbrev E (a j k : Fin 2) := C K (v K) (z K) (c a j)⊓C K (v K) (z K) (c a k)
private abbrev J (d : ℕ) (a b : Fin 2) := OriginalCobleWActualEulerFramedIndex K (A₀ K) (Q₀ K) (P₀ K) d (c a b)
private abbrev F (d : ℕ) (a b : Fin 2) (i : J K d a b) :=
  originalCobleWActualEulerPhysicalFrameData K (A₀ K) (Q₀ K) (P₀ K) (z K) d (c a b) i
private abbrev FAxis := originalCobleDVRSecondW_axisEulerProjection K (v K) (U K)
    (Q₀ K).t (Q₀ K).s (Q₀ K).R 1 0 (originalCobleDVRActualGammaAFiniteEulerDelta K (A₀ K)) false
private abbrev RAxis := originalCobleDVRSecondW_axisEulerProjection K (v K) (U K)
    (Q₀ K).t (P₀ K).s (P₀ K).R 1 0 (originalCobleDVRActualGammaAReciprocalEulerDelta K (A₀ K)) true

private theorem actual_base_GammaA_read (x : W₀ K)
    (hx : q K x∈Set.range (originalCobleGammaConormalAChart K)) :
    ∃ y : Spec (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K (v K) (U K))), g K y=q K x := by
  obtain ⟨y,hy⟩ := hx
  exact ⟨(Q₀ K).e.hom y,
    (Scheme.Hom.comp_apply (Q₀ K).e.hom (g K) y).symm.trans
      ((congrArg (fun h => h y) (Q₀ K).he).trans hy)⟩

private theorem finite_actual_local_read :
    pullback.snd (g K) (q K)≫z K=FAxis K :=
  (original_Coble_DVR_actual_GammaA_local_Euler_compatibility K (A₀ K) (Q₀ K) (z K)
    (originalCobleDVRSecondActualEulerProjection_GammaA K)).trans
      (original_Coble_DVR_GammaA_finite_axis_normalizer_is_actual_local K (A₀ K) (Q₀ K)).symm

private theorem reciprocal_actual_reference_read :
    pullback.snd (originalCobleGammaConormalAChart K) (q K)≫z K=
      originalCobleDVRActualGammaAReciprocalEulerProjection K (A₀ K) (Q₀ K) (P₀ K) :=
  (originalCobleDVRSecondActualEulerProjection_GammaA K).trans
    (originalCobleDVRActualGammaA_whole_finite_reciprocal_Euler_agree K (A₀ K) (Q₀ K) (P₀ K))

private theorem reciprocal_actual_local_read :
    pullback.snd (g K) (q K)≫z K=RAxis K :=
  (original_Coble_DVR_actual_GammaA_local_reciprocal_Euler_compatibility K (A₀ K) (Q₀ K) (P₀ K) (z K)
    (reciprocal_actual_reference_read K)).trans
      (original_Coble_W_reciprocal_axis_projection_is_local_one_zero K (v K) (U K)
        (Q₀ K).t (P₀ K).s (P₀ K).R (originalCobleDVRActualGammaAReciprocalEulerDelta K (A₀ K))).symm

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_finite_vertical_reference_witness
    (d : ℕ) (hE : (E K 1 0 1 : Set (W₀ K)).Nonempty) :
    ∃ i₀ : J K d 1 0, ∃ i₁ : J K d 1 1,
      OriginalCobleWActualReferenceVerticalPairWitness K (z K) d (ULift.up 1) 0 1
        (F K d 1 0 i₀) (F K d 1 1 i₁) := by
  obtain ⟨x,hx,hBase⟩ := original_Coble_W_nonempty_open_meets_actual_GammaA K (A₀ K) (Q₀ K) (E K 1 0 1) hE
  have hB := actual_base_GammaA_read K x hBase
  have hx₀ : z K x∈Xo K 0 := (Scheme.Hom.mem_preimage (z K)).mp (hx.1.2)
  have hx₁ : z K x∈Xo K 1 := (Scheme.Hom.mem_preimage (z K)).mp (hx.2.2)
  obtain ⟨R₀,R₁,hR₀,hR₁⟩ := original_Coble_W_actual_GammaA_prescribed_finite_rows K (A₀ K) (Q₀ K)
  let r := (Q₀ K).s
  let s := originalCobleDVRActualGammaAFiniteCorrectedNativeRow K (A₀ K) (Q₀ K)
  let i₀ : OriginalCobleWActualEulerNativeRowChoice K (A₀ K) (Q₀ K) (P₀ K) 1 0 := .gammaA rfl R₀
  let i₁ : OriginalCobleWActualEulerNativeRowChoice K (A₀ K) (Q₀ K) (P₀ K) 1 1 := .gammaA rfl R₁
  have hi₀ : originalCobleWActualEulerNativeChosenRow K i₀=⟨U K,r⟩ :=
    congrArg (fun w => (⟨U K,w⟩ : OriginalCobleWNativeChosenRow K (v K))) hR₀
  have hi₁ : originalCobleWActualEulerNativeChosenRow K i₁=⟨U K,s⟩ :=
    congrArg (fun w => (⟨U K,w⟩ : OriginalCobleWNativeChosenRow K (v K))) hR₁
  have hr : f K x∈N K r := (congrArg (fun w => f K x∈N K w) hR₀).mp
    (original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K) (U K)
      (Q₀ K).t (Q₀ K).s (FAxis K) (z K) (finite_actual_local_read K) 0 _ _ R₀ x hx₀ hB)
  have hs : f K x∈N K s := (congrArg (fun w => f K x∈N K w) hR₁).mp
    (original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K) (U K)
      (Q₀ K).t (Q₀ K).s (FAxis K) (z K) (finite_actual_local_read K) 1 _ _ R₁ x hx₁ hB)
  obtain ⟨hZ,hRatio⟩ := original_Coble_DVR_GammaA_finite_native_projected_ratio K (A₀ K) (Q₀ K)
    (z K) (originalCobleDVRSecondActualEulerProjection_GammaA K)
  let e := original_Coble_DVR_canonical_unit_cut_ambient_frame K (v K)
    (originalCobleActualGammaAFiniteEulerChart K).t ((A₀ K).α*(A₀ K).y) d (2*(d/6))
  exact original_Coble_W_actual_reference_vertical_witness_from_chosen_same_affine_rows K
    (A₀ K) (Q₀ K) (P₀ K) (z K) d (ULift.up 1) 0 1 i₀ i₁ (U K) r s hi₀ hi₁ e hZ hRatio x hx hr hs

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_reciprocal_vertical_reference_witness
    (d : ℕ) (hE : (E K 0 1 0 : Set (W₀ K)).Nonempty) :
    ∃ i₀ : J K d 0 1, ∃ i₁ : J K d 0 0,
      OriginalCobleWActualReferenceVerticalPairWitness K (z K) d (ULift.up 0) 1 0
        (F K d 0 1 i₀) (F K d 0 0 i₁) := by
  obtain ⟨x,hx,hBase⟩ := original_Coble_W_nonempty_open_meets_actual_GammaA K (A₀ K) (Q₀ K) (E K 0 1 0) hE
  have hB := actual_base_GammaA_read K x hBase
  have hx₀ : z K x∈Xo K 1 := (Scheme.Hom.mem_preimage (z K)).mp (hx.1.2)
  have hx₁ : z K x∈Xo K 0 := (Scheme.Hom.mem_preimage (z K)).mp (hx.2.2)
  obtain ⟨R₁,R₀,hR₁,hR₀⟩ := original_Coble_W_actual_GammaA_prescribed_reciprocal_rows K (A₀ K) (Q₀ K) (P₀ K)
  let r := (P₀ K).s
  let s := originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K (A₀ K) (Q₀ K) (P₀ K)
  let i₀ : OriginalCobleWActualEulerNativeRowChoice K (A₀ K) (Q₀ K) (P₀ K) 0 1 := .gammaAReciprocal rfl R₀
  let i₁ : OriginalCobleWActualEulerNativeRowChoice K (A₀ K) (Q₀ K) (P₀ K) 0 0 := .gammaAReciprocal rfl R₁
  have hi₀ : originalCobleWActualEulerNativeChosenRow K i₀=⟨U K,r⟩ :=
    congrArg (fun w => (⟨U K,w⟩ : OriginalCobleWNativeChosenRow K (v K))) hR₀
  have hi₁ : originalCobleWActualEulerNativeChosenRow K i₁=⟨U K,s⟩ :=
    congrArg (fun w => (⟨U K,w⟩ : OriginalCobleWNativeChosenRow K (v K))) hR₁
  have hr : f K x∈N K r := (congrArg (fun w => f K x∈N K w) hR₀).mp
    (original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K) (U K)
      (Q₀ K).t (P₀ K).s (RAxis K) (z K) (reciprocal_actual_local_read K) 1 _ _ R₀ x hx₀ hB)
  have hs : f K x∈N K s := (congrArg (fun w => f K x∈N K w) hR₁).mp
    (original_Coble_W_actual_local_native_Euler_row_contains_global_point K (v K) (U K)
      (Q₀ K).t (P₀ K).s (RAxis K) (z K) (reciprocal_actual_local_read K) 0 _ _ R₁ x hx₁ hB)
  obtain ⟨hZ,hRatio⟩ := original_Coble_DVR_GammaA_reciprocal_native_projected_ratio K (A₀ K) (Q₀ K)
    (P₀ K) (z K) (reciprocal_actual_reference_read K)
  let e := original_Coble_DVR_canonical_unit_cut_ambient_frame K (v K)
    (originalCobleActualGammaAFiniteEulerChart K).t ((A₀ K).α*(A₀ K).y) d (2*(d/6))
  exact original_Coble_W_actual_reference_vertical_witness_from_chosen_same_affine_rows K
    (A₀ K) (Q₀ K) (P₀ K) (z K) d (ULift.up 0) 1 0 i₀ i₁ (U K) r s hi₀ hi₁ e hZ hRatio x hx hr hs

end EPIPaperISexticProj.E0AlgebraicSpecialization
