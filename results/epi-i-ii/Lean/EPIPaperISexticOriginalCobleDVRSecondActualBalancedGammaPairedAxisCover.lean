import EPIPaperISexticOriginalCobleWActualEulerNativeRowCover
import EPIPaperISexticOriginalCobleDVRSecondEulerActualRefinementCoefficients

/-! Actual Gamma cover by *paired* chosen row ancestries on each
binary base axis, not the W cover by single fibre row charts.
Every patch carries the two genuine Euler rows on the SAME physical
first-family affine; all reference patches use the same actual A/Q/P.
This supplies native conormal local glue on Gamma itself. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev e := (originalCobleStrictTransformIsoSource K).hom
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private abbrev Z (b : Bool) := Proj.basicOpen (grade K) (MvPolynomial.X (k b))
private abbrev f (U₀ : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) U₀
private abbrev AChart := originalCobleGammaConormalAChart K
private abbrev j (U₀ : (Y K).affineOpens) := originalCobleDVRSecondCenterAffineChart K (v K) U₀
private abbrev Qring (U₀ : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U₀
variable (A : D K) (r : Q K A) (s : P K A r)

inductive OriginalCobleDVRSecondActualBalancedGammaAxisPatch (b : Bool)
  | finite (hb : b=false) (rows : ∀ i : Fin 2, OriginalCobleWActualGammaARow K A r i)
  | reciprocal (hb : b=true) (rows : ∀ i : Fin 2, OriginalCobleWActualGammaAReciprocalRow K A r s i)
  | offA (S : T K b) (rows : ∀ i : Fin 2, OriginalCobleWActualOffARow K b S i)

private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b

def originalCobleDVRSecondActualBalancedGammaPatchAffine {b : Bool} :
    C K A r s b → (Y K).affineOpens
  | .finite _ _ => U K A
  | .reciprocal _ _ => U K A
  | .offA S _ => S.r.U

def originalCobleDVRSecondActualBalancedGammaPatchChoice {b : Bool}
    (S : C K A r s b) (i : Fin 2) : OriginalCobleWActualEulerNativeRowChoice K A r s (k b) i :=
  match S with
  | .finite hb X => .gammaA (congrArg k hb) (X i)
  | .reciprocal hb X => .gammaAReciprocal (congrArg k hb) (X i)
  | .offA T₀ X => .offA b rfl T₀ (X i)

theorem original_Coble_DVR_second_actual_balanced_patch_choice_same_affine
    {b : Bool} (S : C K A r s b) (i : Fin 2) :
    (originalCobleWActualEulerNativeChosenRow K
      (originalCobleDVRSecondActualBalancedGammaPatchChoice K A r s S i)).affine =
      originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S := by
  cases S <;> rfl

def originalCobleDVRSecondActualBalancedGammaPatchOpen {b : Bool}
    (S : C K A r s b) : (G K).Opens :=
  (c K) ⁻¹ᵁ (originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S).val

private abbrev W {b : Bool} (S : C K A r s b) := originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S

omit [CharZero K] [IsAlgClosed K] in
private theorem formA_le_axis (b : Bool) :
    Proj.basicOpen (grade K) (formA K)≤Z K b := by
  have h : Proj.basicOpen (grade K) (formA K) = Z K true⊓Z K false :=
    originalCobleGammaBinaryCover_A_overlap K
  cases b
  · exact h.le.trans inf_le_right
  · exact h.le.trans inf_le_left

private theorem actual_reference_in_axis (r : Q K A) (b : Bool) : (c K) ⁻¹ᵁ (U K A).val≤(e K) ⁻¹ᵁ Z K b :=
  ((originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) (U K A)
    (Proj.basicOpen (grade K) (formA K))).mp
      (original_Coble_DVR_GammaA_native_binary_range K A r)).trans
      ((e K).preimage_mono (formA_le_axis K b))

private theorem actual_offA_in_axis (b : Bool) (T₀ : T K b) :
    (c K) ⁻¹ᵁ T₀.r.U.val≤(e K) ⁻¹ᵁ Z K b := by
  have h : originalCobleDVRSecondPhysicalAxisBaseOpen K b≤Z K b := inf_le_left
  exact (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) T₀.r.U (Z K b)).mp
    (T₀.hV.trans ((f K T₀.r.U).preimage_mono h))

theorem original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis
    {b : Bool} (S : C K A r s b) : W K A r s S≤(e K) ⁻¹ᵁ Z K b := by
  cases S with
  | finite hb X => exact actual_reference_in_axis K A r b
  | reciprocal hb X => exact actual_reference_in_axis K A r b
  | offA T₀ X => exact actual_offA_in_axis K b T₀

private theorem reference_mem (r : Q K A) (x : G K)
    (hx : x∈(e K)⁻¹ᵁ Proj.basicOpen (grade K) (formA K)) :
    x∈(c K)⁻¹ᵁ (U K A).val := by
  obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp
    ((congrArg (fun V => x∈V) (originalCobleGammaConormalAChart_range_binary K)).mpr hx)
  have hb : j K (U K A) (r.e.hom y)=x :=
    (Scheme.Hom.comp_apply r.e.hom (j K (U K A)) y).symm.trans
      ((congrArg (fun z => z y) r.he).trans hy)
  exact (congrArg (fun V : Set (G K) => x∈V)
    (originalCobleDVRSecondCenterAffineChart_range K (v K) (U K A))).mp
      ⟨r.e.hom y,hb⟩

private theorem finite_rows : ∀ i : Fin 2, Nonempty (OriginalCobleWActualGammaARow K A r i) := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_GammaA_actual_finite_normalized_native_rows K A r
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem reciprocal_rows : ∀ i : Fin 2, Nonempty (OriginalCobleWActualGammaAReciprocalRow K A r s i) := by
  obtain ⟨h₀,h₁⟩ := original_Coble_DVR_GammaA_actual_reciprocal_normalized_native_rows K A r s
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem offA_rows (b : Bool) (T₀ : T K b)
    [Nontrivial (Qring K T₀.r.U)] :
    ∀ i : Fin 2, Nonempty (OriginalCobleWActualOffARow K b T₀ i) := by
  cases b
  · obtain ⟨h₀,h₁⟩ := original_Coble_W_actual_offA_finite_axis_normalized_native_rows K (v K) T₀
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · obtain ⟨h₀,h₁⟩ := original_Coble_W_actual_offA_reciprocal_axis_normalized_native_rows K (v K) T₀
    intro i
    fin_cases i
    · exact h₀
    · exact h₁

theorem original_Coble_DVR_second_actual_balanced_Gamma_paired_axis_patches_cover
    (b : Bool) : (⨆ S : C K A r s b, W K A r s S)=(e K) ⁻¹ᵁ Z K b := by
  apply le_antisymm
  · exact iSup_le (original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s)
  · intro x hx
    by_cases hA : x∈(e K)⁻¹ᵁ Proj.basicOpen (grade K) (formA K)
    · have hxU := reference_mem K A r x hA
      cases b
      · let X : ∀ i : Fin 2, OriginalCobleWActualGammaARow K A r i :=
          fun i => Classical.choice (finite_rows K A r i)
        exact Opens.mem_iSup.mpr ⟨.finite rfl X,hxU⟩
      · let X : ∀ i : Fin 2, OriginalCobleWActualGammaAReciprocalRow K A r s i :=
          fun i => Classical.choice (reciprocal_rows K A r s i)
        exact Opens.mem_iSup.mpr ⟨.reciprocal rfl X,hxU⟩
    · obtain ⟨T₀,hT⟩ := originalCobleDVRSecondPhysicalAxisChosenData_exists K (v K) b x hx hA
      have hxU : x∈(c K)⁻¹ᵁ T₀.r.U.val := (Scheme.Hom.mem_preimage _).mpr hT
      obtain ⟨y,hy⟩ := (congrArg (fun V : Set (G K) => x∈V)
        (originalCobleDVRSecondCenterAffineChart_range K (v K) T₀.r.U)).mpr hxU
      let _ : Nontrivial (Qring K T₀.r.U) :=
        (show PrimeSpectrum (Qring K T₀.r.U) from y).nontrivial
      let X : ∀ i : Fin 2, OriginalCobleWActualOffARow K b T₀ i :=
        fun i => Classical.choice (offA_rows K b T₀ i)
      exact Opens.mem_iSup.mpr ⟨.offA T₀ X,hxU⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
