import EPIPaperISexticOriginalCobleReesAffinePuncture

/-! The actual old glued scheme is covered by the genuine nonzero Rees
charts of its left arm and its genuine old puncture. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem oldLeft_mem_realReesChart (y : OriginalCobleOldLeftReesArm K) :
    ∃ t : actualReesIndex (OriginalCobleOldCoordinateCenter K),
      y ∈ Set.range (originalCobleOldReesAffineToLeft K t) := by
  let J := OriginalCobleOldCoordinateCenter K
  let U : actualReesIndex J → (OriginalCobleOldLeftReesArm K).Opens :=
    fun t => Proj.basicOpen (ReesG J) (actualReesMonomial J t)
  have hcov : (⨆ t, U t) = ⊤ := nonzero_rees_charts_cover J
  have hy : y ∈ ⨆ t, U t := by
    rw [hcov]
    exact Opens.mem_top y
  obtain ⟨t, ht⟩ := Opens.mem_iSup.mp hy
  let _ : IsOpenImmersion (originalCobleOldReesAffineToLeft K t) :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (ReesG J) (actualReesMonomial J t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one))
  have hRange : (originalCobleOldReesAffineToLeft K t).opensRange = U t :=
    Proj.opensRange_awayι (ReesG J) (actualReesMonomial J t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one
  have ht' : y ∈ (originalCobleOldReesAffineToLeft K t).opensRange := by
    rw [hRange]
    exact ht
  exact ⟨t, Scheme.Hom.mem_opensRange.mp ht'⟩

theorem originalCobleOld_mem_puncture_or_realReesChart (x : OriginalCobleGluedOldArm K) :
    x ∈ originalCobleOldDensePuncture K ∨
      ∃ t : actualReesIndex (OriginalCobleOldCoordinateCenter K),
        x ∈ Set.range (originalCobleOldReesAffineToGlued K t) := by
  let π := originalCobleGluedOldProjection K
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hCov := originalTwoBaseArms_cover (originalCobleOldRosterA K)
    (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl
  rw [originalX₀CoverParameterization_range, Scheme.Opens.opensRange_ι,
    originalCobleOldCenter_complement_eq K] at hCov
  have hx : π x ∈ originalOpen K ⊔ originalCobleMarkedPlaneComplement K := by
    rw [hCov]
    exact Opens.mem_top _
  rcases Opens.mem_sup.mp hx with h | h
  · right
    have hx' : x ∈ j.opensRange := by
      change x ∈ (originalCobleOldLeftEmbedding K).opensRange
      rw [originalCobleOldLeftEmbedding_range K]
      exact (Scheme.Hom.mem_preimage π).mpr h
    obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hx'
    obtain ⟨t, z, hz⟩ := oldLeft_mem_realReesChart K y
    refine ⟨t, z, ?_⟩
    change (originalCobleOldReesAffineToLeft K t ≫ j) z = x
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg j hz).trans hy)
  · exact Or.inl ((Scheme.Hom.mem_preimage π).mpr h)

end EPIPaperISexticProj.E0AlgebraicSpecialization
