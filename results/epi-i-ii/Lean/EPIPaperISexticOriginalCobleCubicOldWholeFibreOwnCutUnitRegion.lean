import EPIPaperISexticOriginalCobleCubicOldWholeFibreUnitOpen
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualTwoCuts
import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalCutIdeal
import EPIPaperISexticOriginalCobleOldActualCartierProduct

/-! The whole original omitted E_i is covered by real own separator
subopens where the same cubic is a unit and the actual Γ+2E_i ideal
agrees with the actual total sextic. The affine equality is preserved
on every smaller actual affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (μ K i)
private abbrev T := ((literalSexticOriginalQuotientToPlane K).ker).comap (π K)
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev P := originalCobleCubicSquarePlaneOpen K 0
private abbrev C (c : planeGrade K 3) :=
  (π K).app (P K) (originalCoblePlaneHomogeneousChartCoefficient K 3 c 0)

theorem original_coble_old_own_Ei_point_has_actual_cubic_unit_region
    (i : Fin 10) (c : planeGrade K 3)
    (hc : originalCobleCubicAtNode K (originalCobleFinTenOrder i) c.val ≠ 0)
    (x : OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)) :
    ∃ U : (Y K).Opens, (p K i) x ∈ U ∧ U ≤ (Y K).basicOpen (C K c) ∧
      ∀ V : (Y K).affineOpens, V.val ≤ U → (D K i).ideal V = (T K).ideal V := by
  let E := originalCobleOldExceptionalLeftFibreIso K i
  let y := E.inv x
  let f : OriginalCobleOldExceptionalLeftFibre K i ⟶ Y K :=
    pullback.fst (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K))
      (originalCobleOldMarkedAffineFieldPoint K i) ≫
      originalCobleOldLeftEmbedding K
  obtain ⟨s,t,hs,hKeep,_,hI,ht,hCover⟩ :=
    originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts K i
  have hy : y ∈ ⨆ j : Fin 2, f ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t j) s).val :=
    hCover.ge (Opens.mem_top y)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hy
  let V₀ := originalCobleOldSeparatorAffineOpen K (t j) s
  have hOver : E.hom ≫ p K i = f :=
    (originalCobleOldExceptionalLeftFibreIso_over_both K i).1
  have hEval : E.hom (E.inv x) = x :=
    (Scheme.Hom.comp_apply E.inv E.hom x).symm.trans
      (congrArg (fun q : OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i) ⟶
        OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i) => q x) E.inv_hom_id)
  have hyx : f y = p K i x :=
    (congrArg (fun q : OriginalCobleOldExceptionalLeftFibre K i ⟶ Y K => q y) hOver).symm.trans
      (congrArg (p K i) hEval)
  have hxV : p K i x ∈ V₀.val := hyx ▸ (show f y ∈ V₀.val from hj)
  have hxUp : p K i x ∈ (Y K).basicOpen (C K c) :=
    original_coble_chosen_cubic_unit_neighbourhood_contains_whole_actual_Ei K i c hc x
  have hEq : (D K i).ideal V₀ = (T K).ideal V₀ :=
    (original_coble_old_Gamma_twice_exceptional_eq_same_product_on_own_cut K i j s t hs ht hI hKeep).trans
      (congrArg (fun F : (Y K).IdealSheafData => F.ideal V₀)
        (originalCobleOld_total_sextic_eq_exceptional_sq_strict K).symm)
  let U := V₀.val ⊓ (Y K).basicOpen (C K c)
  refine ⟨U,Opens.mem_inf.mpr ⟨hxV,hxUp⟩,inf_le_right,?_⟩
  intro V hV
  let h' : V.val ≤ V₀.val := hV.trans inf_le_left
  let ρ := ((Y K).presheaf.map (homOfLE h').op).hom
  exact ((D K i).map_ideal h').symm.trans
    ((congrArg (Ideal.map ρ) hEq).trans ((T K).map_ideal h'))

end EPIPaperISexticProj.E0AlgebraicSpecialization
