import EPIPaperICommonApplicationOriginalFrontOnTwoEnds

/-! A single uncut point gives the pulled Cartier class on an integral total scheme -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} {p : X ⟶ Z} {q : Y ⟶ X}
variable {I : Z.IdealSheafData} {M : InvertibleSheaf Z} {s : Γ(M.obj,⊤)}
variable [IsIntegral X] (y : Y)

include y in
theorem pull_cartier (c : I.IsEffectiveCartier) (h : I.comap (q ≫ p) = ⊤) :
    (I.comap p).IsEffectiveCartier := by
  rw [comap_comp] at h
  have hx : q y ∉ (I.comap p).support := avoids_cut h (TopologicalSpace.Opens.mem_top y)
  apply c.comap_of_isIntegral p
  change genericPoint X ∉ ((I.support.preimage p.continuous) : Set X)
  rw [← support_comap]
  exact ((genericPoint_spec X).mem_open_set_iff
    (I.comap p).support.isClosed.isOpen_compl).mpr ⟨q y,Set.mem_univ _,hx⟩

include y in
theorem pull_section (h : (M.zeroIdealSheaf s).comap (q ≫ p) = ⊤) :
    ∃ c : ((M.zeroIdealSheaf s).comap p).IsEffectiveCartier,
      LineBundleClass.mk c.toInvertibleSheaf = (LineBundleClass.pullback p (LineBundleClass.mk M))⁻¹ := by
  rw [comap_comp,← M.zeroIdealSheaf_pullbackSections] at h
  rw [← M.zeroIdealSheaf_pullbackSections,LineBundleClass.pullback_mk]
  let N := (InvertibleSheaf.pullback p).obj M
  have t : p.pullbackSections M.obj ⊤ s ≠ 0 := by
    intro z
    have d := (N.zeroIdealSheaf_eq_bot_iff _).mpr z
    rw [d,comap_bot] at h
    have a := congrArg Scheme.IdealSheafData.support h
    rw [support_bot,support_top] at a
    exact (show y ∉ (⊥ : TopologicalSpace.Closeds Y) from Set.notMem_empty y)
      ((SetLike.ext_iff.mp a y).mp (Set.mem_univ _))
  exact ⟨N.isEffectiveCartier_zeroIdealSheaf t,N.mk_toInvertibleSheaf_zeroIdealSheaf t⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
