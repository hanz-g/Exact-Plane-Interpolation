import EPIPaperISexticOriginalCobleExceptionalOnEveryOldReesChart

/-! The two exact old chart maps have the native ratio principal preimage.
Only this open statement is elaborated here, independently of any
isomorphism with the pullback. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OldReesOverlapIndex := actualReesIndex (OriginalCobleOldCoordinateCenter K)
abbrev OldReesOverlapChart (s : OldReesOverlapIndex K) :=
  actualReesChart (OriginalCobleOldCoordinateCenter K) s

local instance actual_old_left_chart_isOpenImmersion (s : OldReesOverlapIndex K) :
    IsOpenImmersion (originalCobleOldReesAffineToLeft K s) := by
  change IsOpenImmersion (Proj.awayι (ReesG (OriginalCobleOldCoordinateCenter K))
    (actualReesMonomial (OriginalCobleOldCoordinateCenter K) s)
    (reesAlgebra.monomialDegreeOne_mem_grade s.property.1) Nat.one_pos)
  rw [← Proj.basicOpenIsoSpec_inv_ι]
  infer_instance

theorem actual_old_Rees_glued_chart_isOpenImmersion (s : OldReesOverlapIndex K) :
    IsOpenImmersion (originalCobleOldReesAffineToGlued K s) := by
  let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
    originalCobleOldLeftEmbedding_isOpenImmersion K
  change IsOpenImmersion (originalCobleOldReesAffineToLeft K s ≫ originalCobleOldLeftEmbedding K)
  infer_instance

attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion

theorem actual_old_Rees_overlap_preimage_ratio (s t : OldReesOverlapIndex K) :
    originalCobleOldReesAffineToGlued K s ⁻¹ᵁ (originalCobleOldReesAffineToGlued K t).opensRange =
      PrimeSpectrum.basicOpen (reesChartRatio (OriginalCobleOldCoordinateCenter K) s t) := by
  let L := OriginalCobleOldLeftReesArm K
  let J := OriginalCobleOldCoordinateCenter K
  let j := originalCobleOldLeftEmbedding K
  let f := originalCobleOldReesAffineToLeft K s
  let g := originalCobleOldReesAffineToLeft K t
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion g := actual_old_left_chart_isOpenImmersion K t
  have hg : g.opensRange = Proj.basicOpen (ReesG J) (actualReesMonomial J t) :=
    Proj.opensRange_awayι (ReesG J) (actualReesMonomial J t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.one_pos
  change (f ≫ j) ⁻¹ᵁ (g ≫ j).opensRange = _
  have h₁ : (f ≫ j) ⁻¹ᵁ (g ≫ j).opensRange =
      f ⁻¹ᵁ (j ⁻¹ᵁ (g ≫ j).opensRange) := Scheme.Hom.comp_preimage f j _
  have h₂ : f ⁻¹ᵁ (j ⁻¹ᵁ (g ≫ j).opensRange) = f ⁻¹ᵁ g.opensRange := by
    rw [Scheme.Hom.opensRange_comp, j.preimage_image_eq]
  have h₃ : f ⁻¹ᵁ g.opensRange = PrimeSpectrum.basicOpen (reesChartRatio J s t) :=
    (congrArg (fun V : L.Opens => f ⁻¹ᵁ V) hg).trans (reesChartPreimage_isRatio J s t)
  exact h₁.trans (h₂.trans h₃)

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
