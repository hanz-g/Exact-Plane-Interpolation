import EPIPaperISexticOriginalCobleCubicSquareActualAffineFrames
import EPIPaperISexticOriginalCobleOldGammaExceptionalSchematicUnion
import EPIPaperISexticOriginalCobleOldOffPunctureActualEiPoint
import EPIPaperISexticOriginalCobleCubicOldWholeFibreOwnCutUnitRegion
import EPIPaperISexticOriginalCobleGammaOldPunctureIsP20Open
import EPIPaperISexticOriginalCobleCubicPunctureActualOldNonvanishing
import EPIPaperISexticOriginalCobleCubicSquareActualUnitCofinal
import EPIPaperISexticOriginalCobleOldCubicSquareForeignCutFrame

/-! Pointwise actual affine coverage for the single F/C² frame on the
genuine old schematic Γ∪E_i. The cases use the same original marked
cubic, the original old puncture, and physical labelled cuts. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev f (i : Fin 10) := pullback.fst (π K) (μ K i)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev g := originalCobleActualStrictTransformInclusion K

private theorem good_at_own_exceptional
    (i : Fin 10) (p : planeGrade K 3)
    (hc : originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val ≠ 0)
    (x : E K i) :
    ∃ V : (Y K).affineOpens, f K i x ∈ V.val ∧ originalCobleOldCubicSquareGoodAffine K i p V := by
  obtain ⟨U,hx,hU,hD⟩ := original_coble_old_own_Ei_point_has_actual_cubic_unit_region K i p hc x
  obtain ⟨W,_,hxW,hW,w,ha,hw,hspan,hEq⟩ :=
    original_coble_old_regular_fraction_cofinally_on_actual_unit_region K i p 0 U hU hD (f K i x) hx
  exact ⟨W,hxW,⟨0,hW,w,ha,hw,hspan,hEq⟩⟩

private theorem good_at_Gamma_puncture
    (i : Fin 10) (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i))
    (x : G K) (hx : g K x ∈ originalCobleOldDensePuncture K) :
    ∃ V : (Y K).affineOpens, g K x ∈ V.val ∧ originalCobleOldCubicSquareGoodAffine K i p V := by
  let e := originalCobleStrictTransformIsoSource K
  let z := e.hom x
  let n := e.inv ≫ g K
  have hInv : e.inv z = x :=
    (Scheme.Hom.comp_apply e.hom e.inv x).symm.trans
      (congrArg (fun q : G K ⟶ G K => q x) e.hom_inv_id)
  have hComp : n z = g K x :=
    (Scheme.Hom.comp_apply e.inv (g K) z).trans (congrArg (g K) hInv)
  have hx' : n z ∈ originalCobleOldDensePuncture K := hComp.symm ▸ hx
  have hZ := original_coble_binary_point_over_actual_old_puncture_is_in_P20_open K z hx'
  obtain ⟨j,hj⟩ :=
    original_coble_cubic_on_true_binary_P20_puncture_lies_in_actual_old_unit_open
      K (originalCobleFinTenOrder i) p k hk hp z hZ hx'
  let c := originalCobleOldCubicOnProjectivePreimage K p j
  let U := (Y K).basicOpen c ⊓ originalCobleOldDensePuncture K
  have hxU : g K x ∈ U := hComp ▸ hj
  have hD (V : (Y K).affineOpens) (hV : V.val ≤ U) :
      (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal V =
        (((literalSexticOriginalQuotientToPlane K).ker).comap (π K)).ideal V :=
    original_coble_old_Gamma_twice_exceptional_and_total_eq_on_actual_puncture K i V
      (hV.trans inf_le_right)
  obtain ⟨W,_,hxW,hW,w,ha,hw,hspan,hEq⟩ :=
    original_coble_old_regular_fraction_cofinally_on_actual_unit_region
      K i p j U inf_le_left hD (g K x) hxU
  exact ⟨W,hxW,⟨j,hW,w,ha,hw,hspan,hEq⟩⟩

private theorem good_at_Gamma_foreign_exceptional
    (i l : Fin 10) (hli : l ≠ i) (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i))
    (x : G K) (z : E K l) (he : f K l z = g K x) :
    ∃ V : (Y K).affineOpens, g K x ∈ V.val ∧ originalCobleOldCubicSquareGoodAffine K i p V := by
  let e := originalCobleOldExceptionalLeftFibreIso K l
  let y := e.inv z
  let m : OriginalCobleOldExceptionalLeftFibre K l ⟶ Y K :=
    pullback.fst (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K))
      (originalCobleOldMarkedAffineFieldPoint K l) ≫ originalCobleOldLeftEmbedding K
  have hM : e.hom ≫ f K l = m := (originalCobleOldExceptionalLeftFibreIso_over_both K l).1
  have hInv : e.hom y = z :=
    (Scheme.Hom.comp_apply e.inv e.hom z).symm.trans
      (congrArg (fun q : E K l ⟶ E K l => q z) e.inv_hom_id)
  have hyz : m y = f K l z :=
    (congrArg (fun q : OriginalCobleOldExceptionalLeftFibre K l ⟶ Y K => q y) hM).symm.trans
      ((Scheme.Hom.comp_apply e.hom (f K l) y).trans (congrArg (f K l) hInv))
  obtain ⟨s,t,hs,hKeep,hEx,hI,ht,hCover⟩ :=
    originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts K l
  have hy : y ∈ ⨆ b : Fin 2, m ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t b) s).val :=
    hCover.ge (Opens.mem_top y)
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hy
  have hx : g K x ∈ (originalCobleOldSeparatorAffineOpen K (t b) s).val :=
    (hyz.trans he) ▸ (show m y ∈ (originalCobleOldSeparatorAffineOpen K (t b) s).val from hb)
  obtain ⟨V,hv,hV,w,ha,hw,hspan,hEq⟩ :=
    original_coble_old_cubic_square_fraction_at_Gamma_point_on_foreign_cut
      K i l hli p k hk hp b s t hs ht hI hKeep (hEx i hli.symm) x hx
  exact ⟨V,hv,⟨0,hV,w,ha,hw,hspan,hEq⟩⟩

theorem original_coble_old_actual_Gamma_Ei_union_is_covered_by_same_cubic_good_affines
    (i : Fin 10) (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hc : originalCobleCubicAtNode K (originalCobleFinTenOrder i) p.val ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i))
    (x : originalCobleOldGammaExceptionalUnion K i) :
    ∃ V : (Y K).affineOpens, originalCobleOldGammaExceptionalUnionInclusion K i x ∈ V.val ∧
      originalCobleOldCubicSquareGoodAffine K i p V := by
  let y := originalCobleOldGammaExceptionalUnionInclusion K i x
  have hY : y ∈ Set.range (g K) ∪ Set.range (f K i) :=
    (original_coble_old_Gamma_and_labelled_Ei_union_range K i).le ⟨x,rfl⟩
  rcases hY with ⟨z,hz⟩ | ⟨z,hz⟩
  · by_cases hP : g K z ∈ originalCobleOldDensePuncture K
    · obtain ⟨V,hV,hData⟩ := good_at_Gamma_puncture K i p k hk hp z hP
      exact ⟨V,(congrArg (fun w : Y K => w ∈ V.val) hz).mp hV,hData⟩
    · obtain ⟨l,a,ha⟩ := original_coble_old_off_puncture_point_lies_on_labelled_actual_Ei K (g K z) hP
      by_cases hl : l = i
      · subst l
        obtain ⟨V,hV,hData⟩ := good_at_own_exceptional K i p hc a
        exact ⟨V,(congrArg (fun w : Y K => w ∈ V.val) (ha.trans hz)).mp hV,hData⟩
      · obtain ⟨V,hV,hData⟩ := good_at_Gamma_foreign_exceptional K i l hl p k hk hp z a ha
        exact ⟨V,(congrArg (fun w : Y K => w ∈ V.val) hz).mp hV,hData⟩
  · obtain ⟨V,hV,hData⟩ := good_at_own_exceptional K i p hc z
    exact ⟨V,(congrArg (fun w : Y K => w ∈ V.val) hz).mp hV,hData⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
