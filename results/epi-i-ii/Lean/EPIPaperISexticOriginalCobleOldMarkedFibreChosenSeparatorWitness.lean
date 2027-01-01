import EPIPaperISexticOriginalCobleOldMarkFibrePolynomialCover

/-! Retain the actual chosen separator witnesses when constructing the
original full E_i polynomial cover. The same chart rings, inclusions,
ratio maps and marks are preserved. This is stronger than the earlier
mere Nonempty because the local individual-ideal formula needs the
actual generator and the exclusion of every foreign label. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII EPIOneMarkedRees
open EPI.CobleReesSeparatorCut EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalActualOldMarkedFibrePolynomialCover_with_same_separator (i : Fin 10) :
    ∃ C : ActualOldMarkedFibrePolynomialCover K i,
      C.sep ≠ 0 ∧
      IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i)) (Ideal.span (Set.singleton C.sep)) ∧
      (∀ k : Fin 10, k ≠ i → C.sep ∈ markedIdeal (originalCobleAffineOrderedMark K k)) ∧
      (OriginalCobleOldCoordinateCenter K).map (algebraMap (Poly₂ K) (Localization.Away C.sep)) =
        (markedIdeal (originalCobleAffineOrderedMark K i)).map (algebraMap (Poly₂ K) (Localization.Away C.sep)) ∧
      (∀ j, (C.index j).val = C.sep * markedGenerator (originalCobleAffineOrderedMark K i) j) := by
  classical
  obtain ⟨s,t,hs,hKeep,hEx,hI,ht,hC⟩ :=
    originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts K i
  choose q l hCart hImm hK hRatio using
    (fun b => original_actual_old_marked_Ei_separator_affine_open K i b s t hs ht hI hKeep)
  have hCov : Set.range (l 0) ∪ Set.range (l 1) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    let p := OldMarkedFibre₁_toLeft K i
    let j := originalCobleOldLeftEmbedding K
    let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
    have hx : x ∈ ⨆ b : Fin 2, (p ≫ j) ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t b) s).val :=
      (congrArg (fun U : (OldMarkedFibre₁ K i).Opens => x ∈ U) hC).mpr (by trivial)
    obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hx
    let F := originalCobleOldActualSeparatorLeftArrow K (t b) s
    let _ : IsOpenImmersion F := originalCobleOldActualSeparatorLeftArrow_openImmersion K (t b) s
    let _ : IsOpenImmersion (l b) := hImm b
    have hR : (F ≫ j).opensRange = (originalCobleOldSeparatorAffineOpen K (t b) s).val :=
      originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K (t b) s
    have hJ : (p ≫ j) ⁻¹ᵁ (F ≫ j).opensRange = p ⁻¹ᵁ F.opensRange := by
      rw [Scheme.Hom.comp_preimage, Scheme.Hom.opensRange_comp, Scheme.Hom.preimage_image_eq]
    rw [← hR, hJ, ← actualCartesianOpensRange (hCart b)] at hb
    have hRange : x ∈ Set.range (l b) := hb
    have hi : b = 0 ∨ b = 1 := by fin_cases b <;> decide
    rcases hi with h | h
    · exact Or.inl (h ▸ hRange)
    · exact Or.inr (h ▸ hRange)

  exact ⟨⟨s,t,q,l,hCart,hImm,hK,hRatio,hCov⟩,hs,hKeep,hEx,hI,ht⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
