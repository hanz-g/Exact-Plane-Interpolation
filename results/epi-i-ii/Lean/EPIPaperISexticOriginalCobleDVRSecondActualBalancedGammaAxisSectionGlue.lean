import EPIPaperISexticOriginalCobleDVRSecondActualBalancedGammaPatchNativeFrame
import EPIPaperISexticOriginalCobleDVRSecondActualBalancedSameAxisConormalClasses

/-! Glue the two genuine Euler conormal classes on each actual binary
axis of Gamma. Pointwise comparison uses a true common smaller original
first-family regular pair, the same chosen row ancestry, and the native
module sheaf axiom. No W cover or abstract conormal model is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules BiranII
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
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (r : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A r
variable (A : D K) (r : Q K A) (s : P K A r)
private abbrev C (b : Bool) := OriginalCobleDVRSecondActualBalancedGammaAxisPatch K A r s b
private abbrev V {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchAffine K A r s S
private abbrev W {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchOpen K A r s S
private abbrev z {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaPatchClass K A r s S i
private abbrev choiceRow {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  originalCobleDVRSecondActualBalancedGammaPatchChoice K A r s S i
private abbrev Urow {b : Bool} (S : C K A r s b) (i : Fin 2) :=
  (originalCobleWActualEulerNativeChosenRow K (choiceRow K A r s S i)).affine
private abbrev firstRow {b : Bool} (S : C K A r s b) :=
  originalCobleDVRSecondActualBalancedGammaPatchPair K A r s S

private theorem patch_class_restriction_read {b : Bool} (S : C K A r s b) (i : Fin 2)
    (t : OriginalCobleDVRSecondCentralPairIndex K (v K)) (h : t.U≤V K A r s S) :
    (M K).presheaf.map (homOfLE ((c K).preimage_mono
      (show t.U.val≤(V K A r s S).val from h))).op (z K A r s S i) =
    (M K).presheaf.map ((Opens.map (c K).base).map
      (homOfLE (show t.U.val≤(Urow K A r s S i).val from
        h.trans (original_Coble_DVR_second_actual_balanced_patch_choice_same_affine
          K A r s S i).symm.le))).op
      (originalCobleDVRSecondActualEulerConormalChosenClass K (choiceRow K A r s S i)) := by
  cases S <;> rfl

private theorem res_comp {X : Scheme.{u}} (N : X.Modules)
    {V₀ V₁ V₂ : X.Opens} (i₀ : V₀⟶V₁) (i₁ : V₁⟶V₂) (w : Γ(N,V₂)) :
    N.presheaf.map i₀.op (N.presheaf.map i₁.op w) =
      N.presheaf.map (i₀≫i₁).op w :=
  (ConcreteCategory.congr_hom (N.presheaf.map_comp i₁.op i₀.op) w).symm

/-- Agreement on the actual intersection of any two paired patches on
one fixed binary base axis. Local native row comparison is detected on
a common genuine first-family pair refinement around each point. -/
theorem original_Coble_DVR_second_actual_balanced_Gamma_axis_patch_classes_agree
    {b : Bool} (S₀ S₁ : C K A r s b) (i : Fin 2) :
    (M K).presheaf.map (homOfLE (inf_le_left : W K A r s S₀⊓W K A r s S₁≤W K A r s S₀)).op
      (z K A r s S₀ i) =
    (M K).presheaf.map (homOfLE (inf_le_right : W K A r s S₀⊓W K A r s S₁≤W K A r s S₁)).op
      (z K A r s S₁ i) := by
  let B := W K A r s S₀⊓W K A r s S₁
  let j₀ : B⟶W K A r s S₀ := homOfLE inf_le_left
  let j₁ : B⟶W K A r s S₁ := homOfLE inf_le_right
  apply TopCat.Presheaf.IsSheaf.section_ext (M K).isSheaf
  intro x hx
  have hx₀ : c K x∈(V K A r s S₀).val := (Scheme.Hom.mem_preimage _).mp
    (show x∈W K A r s S₀ from (Opens.mem_inf.mp hx).1)
  have hx₁ : c K x∈(V K A r s S₁).val := (Scheme.Hom.mem_preimage _).mp
    (show x∈W K A r s S₁ from (Opens.mem_inf.mp hx).2)
  obtain ⟨L,h₀,h₁,hxL,hB⟩ := originalCobleDVRSecondGamma_common_first_affine_refinement
    K (v K) (V K A r s S₀) (V K A r s S₁) B x hx hx₀ hx₁
  let R := firstRow K A r s S₀
  have hR : R.U=V K A r s S₀ :=
    original_Coble_DVR_second_actual_balanced_Gamma_patch_pair_open K A r s S₀
  let t := originalCobleDVRSecondActualConormalRestrictedPair K (v K) R L
    (h₀.trans hR.symm.le) (c K x) hxL
  have ht : t.U=L :=
    original_Coble_DVR_second_actual_conormal_restricted_pair_open K (v K) R L
      (h₀.trans hR.symm.le) (c K x) hxL
  let B' := (c K) ⁻¹ᵁ t.U.val
  have hB' : B'≤B :=
    (congrArg (fun U₀ : (Y K).affineOpens => (c K) ⁻¹ᵁ U₀.val) ht).le.trans hB
  have hxB' : x∈B' :=
    (congrArg (fun U₀ : (Y K).affineOpens => x∈(c K) ⁻¹ᵁ U₀.val) ht).mpr
      ((Scheme.Hom.mem_preimage _).mpr hxL)
  have h₀' : t.U≤V K A r s S₀ := ht.le.trans h₀
  have h₁' : t.U≤V K A r s S₁ := ht.le.trans h₁
  let k : B'⟶B := homOfLE hB'
  let k₀ : B'⟶W K A r s S₀ := homOfLE ((c K).preimage_mono
    (show t.U.val≤(V K A r s S₀).val from h₀'))
  let k₁ : B'⟶W K A r s S₁ := homOfLE ((c K).preimage_mono
    (show t.U.val≤(V K A r s S₁).val from h₁'))
  have hEq₀ : k≫j₀=k₀ := Subsingleton.elim _ _
  have hEq₁ : k≫j₁=k₁ := Subsingleton.elim _ _
  have hA := patch_class_restriction_read K A r s S₀ i t h₀'
  have hB₁ := patch_class_restriction_read K A r s S₁ i t h₁'
  have hNative := original_Coble_DVR_second_actual_same_axis_Euler_conormal_classes K
    (choiceRow K A r s S₀ i) (choiceRow K A r s S₁ i) t
    (h₀'.trans (original_Coble_DVR_second_actual_balanced_patch_choice_same_affine K A r s S₀ i).symm.le)
    (h₁'.trans (original_Coble_DVR_second_actual_balanced_patch_choice_same_affine K A r s S₁ i).symm.le)
  have hLoc : (M K).presheaf.map k₀.op (z K A r s S₀ i)=
      (M K).presheaf.map k₁.op (z K A r s S₁ i) :=
    hA.trans (hNative.symm.trans hB₁.symm)
  refine ⟨B',hB',hxB',?_⟩
  exact (res_comp (M K) k j₀ _).trans
    ((congrArg (fun j : B'⟶W K A r s S₀ => (M K).presheaf.map j.op (z K A r s S₀ i)) hEq₀).trans
      (hLoc.trans
        ((congrArg (fun j : B'⟶W K A r s S₁ => (M K).presheaf.map j.op (z K A r s S₁ i)) hEq₁).symm.trans
          (res_comp (M K) k j₁ _).symm)))

private abbrev axis (b : Bool) := (originalCobleStrictTransformIsoSource K).hom ⁻¹ᵁ
  Proj.basicOpen (grade K) (MvPolynomial.X (if b then 0 else 1 : Fin 2))
private abbrev inc {b : Bool} (S : C K A r s b) : W K A r s S ⟶ axis K b :=
  homOfLE (original_Coble_DVR_second_actual_balanced_Gamma_patch_le_axis K A r s S)

private theorem exists_axis_section (b : Bool) (i : Fin 2) :
    ∃! w : Γ(M K,axis K b), ∀ S : C K A r s b,
      (M K).presheaf.map (inc K A r s S).op w = z K A r s S i := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (G K)) := ⟨(M K).presheaf,(M K).isSheaf⟩
  have hCov : axis K b≤⨆ S : C K A r s b,W K A r s S :=
    (original_Coble_DVR_second_actual_balanced_Gamma_paired_axis_patches_cover K A r s b).ge
  exact F.existsUnique_gluing' (W K A r s) (axis K b) (inc K A r s) hCov
    (fun S => z K A r s S i)
    (fun S₀ S₁ => original_Coble_DVR_second_actual_balanced_Gamma_axis_patch_classes_agree K A r s S₀ S₁ i)

/-- The two globally glued native Euler conormal sections on a TRUE
binary axis of the original Gamma. -/
def originalCobleDVRSecondActualBalancedGammaAxisConormalSection
    (b : Bool) (i : Fin 2) : Γ(M K,axis K b) :=
  Classical.choose (exists_axis_section K A r s b i)

theorem original_Coble_DVR_second_actual_balanced_Gamma_axis_section_read
    {b : Bool} (S : C K A r s b) (i : Fin 2) :
    (M K).presheaf.map (inc K A r s S).op
      (originalCobleDVRSecondActualBalancedGammaAxisConormalSection K A r s b i) =
      z K A r s S i := (Classical.choose_spec (exists_axis_section K A r s b i)).1 S

end EPIPaperISexticProj.E0AlgebraicSpecialization
