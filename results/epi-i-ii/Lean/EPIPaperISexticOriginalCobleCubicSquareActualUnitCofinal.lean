import EPIPaperISexticOriginalCobleCubicUnitRegionActualFraction
import EPIPaperISexticOriginalCobleOldStrictTransformRegularAtlas
import EPIPaperISexticOriginalCobleExceptionalPowersAffineFrames
import EPIActualAffineSquareFractionRefinement

/-! Cofinal regular F/C² frames on the physical cubic unit region.
The only ideal input is the actual equality with the total divisor
on this region, obtained separately on the own cut and the puncture. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPI.ActualAffineSquareFractionRefinement
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev T := ((literalSexticOriginalQuotientToPlane K).ker).comap (π K)
private abbrev D' (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev P (j : Fin 3) := originalCobleCubicSquarePlaneOpen K j
private abbrev C (p : planeGrade K 3) (j : Fin 3) :=
  (π K).app (P K j) (originalCoblePlaneHomogeneousChartCoefficient K 3 p j)
private abbrev C' (p : planeGrade K 3) (j : Fin 3) (V : (Y K).affineOpens)
    (hV : V.val ≤ (π K) ⁻¹ᵁ P K j) :=
  (π K).appLE (P K j) V.val hV (originalCoblePlaneHomogeneousChartCoefficient K 3 p j)
private abbrev F' (j : Fin 3) (V : (Y K).affineOpens) (hV : V.val ≤ (π K) ⁻¹ᵁ P K j) :=
  (π K).appLE (P K j) V.val hV
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) j)

private theorem restrict_unit_from_basicOpen {X : Scheme.{u}} (U V : X.Opens)
    (c : Γ(X,U)) (hV : V ≤ X.basicOpen c) :
    IsUnit (X.presheaf.map (homOfLE (hV.trans (X.basicOpen_le c))).op c) := by
  let hU : X.basicOpen c ≤ U := X.basicOpen_le c
  let m : V ⟶ X.basicOpen c := homOfLE hV
  let n : X.basicOpen c ⟶ U := homOfLE hU
  have h : (homOfLE (hV.trans hU) : V ⟶ U) = m ≫ n := Subsingleton.elim _ _
  have h0 : IsUnit (X.presheaf.map n.op c) := X.toRingedSpace.isUnit_res_basicOpen c
  rw [h,op_comp,Functor.map_comp]
  exact h0.map (X.presheaf.map m.op).hom

theorem original_coble_old_regular_fraction_cofinally_on_actual_unit_region
    (i : Fin 10) (p : planeGrade K 3) (j : Fin 3) (U : (Y K).Opens)
    (hC : U ≤ (Y K).basicOpen (C K p j))
    (hD : ∀ V : (Y K).affineOpens, V.val ≤ U → (D' K i).ideal V = (T K).ideal V)
    (x : Y K) (hx : x ∈ U) :
    ∃ (W : (Y K).affineOpens) (_ : W.val ≤ U) (_ : x ∈ W.val)
      (hW : W.val ≤ (π K) ⁻¹ᵁ P K j),
      ∃ w : Γ(Y K,W.val), IsRegular ((C' K p j W hW)^2) ∧ IsRegular w ∧
        (D' K i).ideal W = Ideal.span (Set.singleton w) ∧
        (C' K p j W hW)^2*w = F' K j W hW := by
  obtain ⟨A,hxA,g,hg,hG⟩ := originalCobleOldStrictTransform_regular_principal_everywhere K x
  obtain ⟨B,hxB,e,hE⟩ := originalCobleOldExceptionalPowers_regular_principal_on_ambient K x
  have hEdge : x ∈ U ⊓ (A.val ⊓ B.val) :=
    Opens.mem_inf.mpr ⟨hx,Opens.mem_inf.mpr ⟨hxA,hxB⟩⟩
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVU⟩ :=
    (Y K).isBasis_affineOpens.exists_subset_of_mem_open hEdge (U ⊓ (A.val ⊓ B.val)).isOpen
  let W : (Y K).affineOpens := ⟨V,hV⟩
  let hu : W.val ≤ U := hVU.trans inf_le_left
  let hA : W.val ≤ A.val := hVU.trans (inf_le_right.trans inf_le_left)
  let hB : W.val ≤ B.val := hVU.trans (inf_le_right.trans inf_le_right)
  let hW : W.val ≤ (π K) ⁻¹ᵁ P K j := (hu.trans hC).trans ((Y K).basicOpen_le (C K p j))
  let g' := restrictRing hA g
  let E := restrictRing hB (e ^ 2)
  have hG' : (D K).ideal W = Ideal.span (Set.singleton g') :=
    actual_affine_ideal_restrict_span hA (D K) g hG
  have hE' : ((J K)^2).ideal W = Ideal.span (Set.singleton E) :=
    actual_affine_ideal_restrict_span hB ((J K)^2) (e^2) (hE 2).2
  have hg' : IsRegular g' := actual_regular_restrict_affine hA hg
  have hEreg : IsRegular (e^2) :=
    ⟨isLeftRegular_iff.mpr (hE 2).1,(isLeftRegular_iff.mpr (hE 2).1).right_of_commute
      (fun z => mul_comm _ z)⟩
  have hEr : IsRegular E := actual_regular_restrict_affine hB hEreg
  have hTotal : (T K).ideal W = Ideal.span (Set.singleton (E*g')) := by
    have h := congrArg (fun L : (Y K).IdealSheafData => L.ideal W)
      (originalCobleOld_total_sextic_eq_exceptional_sq_strict K)
    have hMul : ((J K)^2 * D K).ideal W = ((J K)^2).ideal W * (D K).ideal W := rfl
    exact h.trans (hMul.trans ((congrArg₂ (· * ·) hE' hG').trans
      (Ideal.span_singleton_mul_span_singleton E g')))
  have hp : Ideal.span (Set.singleton (E*g')) = Ideal.span (Set.singleton (F' K j W hW)) :=
    hTotal.symm.trans (original_coble_actual_old_total_sextic_ideal_generated_by_F_frame K j W hW)
  obtain ⟨r,hr⟩ := Ideal.span_singleton_le_span_singleton.mp hp.le
  have hfprod : IsRegular (F' K j W hW*r) := hr ▸ hEr.mul hg'
  have hf : IsRegular (F' K j W hW) := hfprod.of_mul_left
  have hc : IsUnit (C' K p j W hW) :=
    restrict_unit_from_basicOpen _ W.val (C K p j) (hu.trans hC)
  obtain ⟨w,hw,_⟩ :=
    original_coble_cubic_square_fraction_on_actual_unit_region K i p j W hW hc hf (hD W hu)
  exact ⟨W,hu,hxV,hW,w,hc.isRegular.pow 2,hw.2.1,hw.2.2,hw.1⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
