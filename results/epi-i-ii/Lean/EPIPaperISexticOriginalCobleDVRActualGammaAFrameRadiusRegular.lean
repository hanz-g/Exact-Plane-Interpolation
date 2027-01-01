import EPIPaperISexticOriginalCobleDVRCanonicalUnitCutRadius
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau
import EPIPaperISexticOriginalCobleDVRFirstExceptionalRegularPair
import EPIPaperISexticOriginalCobleDVRSecondAffineReesIntegral

/-! The literal radius appearing in the chosen original Γ_A Euler
frame generates the actual first marked exceptional ideal and is
regular modulo the same actual τ. The proof uses its nonzero conductor
image in the actual Γ quotient, then the real old affine domain. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev M := originalCobleDVRFirstMarkedExceptionalIdeal K (v K)
private abbrev τ (A : D K) := originalCobleDVRSecondAffineTau K (v K) (U K A)
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A (originalCobleDVRActualGammaAFrameNativeRadius K)

theorem originalCobleDVRActualGammaAFrameRadius_generates (A : D K) :
    (M K).ideal (U K A)=Ideal.span (Set.singleton (u K A)) :=
  originalCobleDVRCanonicalNativeGammaUnitRadius_generates K (v K) (C K).t (A.α*A.y)

private theorem actualGammaA_unit_old_nonempty_domain (A : D K) :
    IsDomain Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K (v K) (U K A)).val) := by
  obtain ⟨e,_,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let j := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
  let E := Spec.map (CommRingCat.ofHom e.toRingHom)
  let z : Spec (CommRingCat.of (SrcA K)) := originalCobleActualABranchPrime K (false,0)
  let x := j (E z)
  let o := originalCobleDVROldToFirst K (v K)
  let i := originalCobleActualStrictTransformInclusion K
  let k := originalCobleDVRSecondCenterInclusion K (v K)
  have hx : x∈k⁻¹ᵁ (U K A).val := by
    change x∈(k⁻¹ᵁ (U K A).val : Set (OriginalCobleActualStrictTransform K))
    exact (congrArg (fun S : Set (OriginalCobleActualStrictTransform K) => x∈S)
      (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))).mp ⟨E z,rfl⟩
  have hy : o (i x)∈(U K A).val :=
    (congrArg (fun p : Y K => p∈(U K A).val) (Scheme.Hom.comp_apply i o x)).mp
      ((Scheme.Hom.mem_preimage k).mp hx)
  exact originalCobleDVRCanonicalOldCommonAffine_domain K (v K) (C K).s (C K).t (C K).ht
    (U K A) (original_Coble_DVR_unit_cut_le_selected_chart K (v K) (C K).t (A.α*A.y)) (i x) hy

theorem originalCobleDVRActualGammaAFrameRadius_old_regular (A : D K) :
    IsRegular (ρ K A (u K A)) := by
  let _ : IsDomain Γ(OriginalCobleGluedOldArm K,(originalCobleDVRSecondAffineOldOpen K (v K) (U K A)).val) :=
    actualGammaA_unit_old_nonempty_domain K A
  obtain ⟨e,he,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let q := Ideal.Quotient.mk (J K A)
  have hP : originalCobleCoframePolyFiniteA K≠0 := fun hz => (C K).hn ((C K).hP.trans hz)
  have hu : e (q (u K A))=originalCobleCoframePolyFiniteA K :=
    (he (originalCobleDVRActualGammaAFrameNativeRadius K)).trans A.radius
  apply IsRegular.of_ne_zero
  intro hz
  have hm : u K A∈Ideal.span (Set.singleton (τ K A)) :=
    (congrArg (fun H => u K A∈H) (originalCobleDVRSecondAffineReduction_kernel K (v K) (U K A))).mp
      (RingHom.mem_ker.mpr hz)
  have hI : Ideal.span (Set.singleton (τ K A))≤J K A := by
    apply Ideal.span_le.mpr
    intro z hz'
    have hzEq : z=τ K A := Set.mem_singleton_iff.mp hz'
    rw [hzEq]
    exact originalCobleDVRSecondAffineTau_mem_center K (v K) (U K A)
  have hq : q (u K A)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hI hm)
  exact hP (hu.symm.trans ((congrArg e hq).trans (map_zero e)))

theorem originalCobleDVRActualGammaAFrameRadius_regular_pair (A : D K) :
    IsLeftRegular (τ K A) ∧
      IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton (τ K A))) (u K A)) := by
  have hu := originalCobleDVRActualGammaAFrameRadius_generates K A
  have hr := originalCobleDVRActualGammaAFrameRadius_old_regular K A
  let f := ρ K A
  have hOld := original_Coble_first_exceptional_actual_affine_image_in_old K (v K) (U K A)
  have hJ : (originalCobleOldExceptionalIdeal K).ideal (originalCobleDVRSecondAffineOldOpen K (v K) (U K A)) =
      Ideal.span (Set.singleton (f (u K A))) :=
    hOld.symm.trans ((congrArg (Ideal.map f) hu).trans
      ((Ideal.map_span f (Set.singleton (u K A))).trans (congrArg Ideal.span Set.image_singleton)))
  exact original_Coble_first_exceptional_pair_regular_on_actual_affine K (v K) (U K A)
    (u K A) (f (u K A)) hu hJ hr

end EPIPaperISexticProj.E0AlgebraicSpecialization
