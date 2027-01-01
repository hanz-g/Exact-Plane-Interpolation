import EPIPaperISexticOriginalBinaryProjGlueRegularGerm
import EPIPaperISexticOriginalNormalizationSourceOpenShrink
import EPIPaperISexticOriginalNormalizationGammaFromSourceOpen

/-! For the true finite normalization, a function regular at every point
of an original source fibre is represented on the inverse image of an
actual neighborhood of that target point. The section uses the canonical
comparison with the original binary Proj, and its readback is the same γ. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev P := Proj (grade K)
private abbrev Q := LiteralSexticQuotientProj K
private abbrev N := literalOriginalAbsoluteNormalization K
private abbrev n := literalOriginalAbsoluteNormalizationToQ K
private abbrev c := literalOriginalAbsoluteNormalizationToSource K

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalization_gamma_hits_regular_on_fibre
    (y : Q K) (r : (Q K).functionField)
    (h : ∀ x : N K, n K x = y →
      literalOriginalGenericFieldArrow K r ∈ originalBinaryProjRegularSubring K (c K x)) :
    ∃ (U : (Q K).Opens) (_ : y ∈ U) (hη : genericPoint (Q K) ∈ U)
      (b : Γ(N K, n K ⁻¹ᵁ U)), literalOriginalAbsNormalizationToFunctionField K U hη b = r := by
  let α := literalOriginalGenericFieldArrow K
  let ρ := α r
  let η := genericPoint (P K)
  let V := originalBinaryProjRegularOpen K ρ
  let T := c K ⁻¹ᵁ V
  let U := originalNormalizationBaseOfSourceOpen K T
  obtain ⟨B, hB, d, hd⟩ := TopCat.Presheaf.exists_germ_eq (P K).presheaf (x := η) ρ
  have hηV : η ∈ V := by
    change ρ ∈ originalBinaryProjRegularSubring K η
    exact (originalBinaryProjRegularSubring_mem_iff K η ρ).mpr ⟨B, hB, hB, d, hd⟩
  have hyU : y ∈ U :=
    (originalNormalizationBaseOfSourceOpen_mem_iff K T y).mpr (fun x hx => h x hx)
  have hηU : genericPoint (Q K) ∈ U :=
    ((genericPoint_spec (Q K)).mem_open_set_iff U.isOpen).mpr ⟨y, ⟨Set.mem_univ y, hyU⟩⟩
  have hUV : n K ⁻¹ᵁ U ≤ c K ⁻¹ᵁ V :=
    (originalNormalizationBaseOfSourceOpen_le_iff K U T).mp le_rfl
  obtain ⟨a, ha⟩ := originalBinaryProj_glue_regular_germ K ρ V hηV (fun _ he => he)
  let b : Γ(N K, n K ⁻¹ᵁ U) :=
    (N K).presheaf.map (homOfLE hUV).op ((c K).app V a)
  have hb : literalOriginalAbsNormalizationToFunctionField K U hηU b =
      (inv α) ((P K).presheaf.germ V η hηV a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (originalNormalization_gamma_of_original_source_section K U hηU V hηV hUV)) a
  let _ : IsIso α := literalOriginalGenericFieldArrow_isIso K
  have hα : (inv α) ρ = r :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id α)) r
  exact ⟨U, hyU, hηU, b, hb.trans ((congrArg (fun t => (inv α) t) ha).trans hα)⟩

end EPIPaperISexticProj
