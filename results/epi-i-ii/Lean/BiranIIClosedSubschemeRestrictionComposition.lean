import BiranIIClosedSubschemeAffineSectionEqualizer

/-! The closed restriction arrows on a fixed actual affine open
compose on the nose, and a disjoint finite closed family stays
distributive under an arbitrary closed intersection. -/
namespace BiranII.ClosedSubschemeRestrictionComposition
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.ClosedSubschemeAffineSectionEqualizer BiranII.ClosedUnionAffineEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_closedNativeRestriction_comp
    {X : Scheme.{u}} {I J K : X.IdealSheafData} (h : I ≤ J) (k : J ≤ K)
    (U : X.affineOpens) :
    closedNativeRestriction h U ≫ closedNativeRestriction k U =
      closedNativeRestriction (h.trans k) U := by
  let f : K.subscheme ⟶ J.subscheme := Scheme.IdealSheafData.inclusion k
  let g : J.subscheme ⟶ I.subscheme := Scheme.IdealSheafData.inclusion h
  let l : K.subscheme ⟶ I.subscheme := Scheme.IdealSheafData.inclusion (h.trans k)
  let UI := I.subschemeι ⁻¹ᵁ U.val
  let UJ := J.subschemeι ⁻¹ᵁ U.val
  let UK := K.subschemeι ⁻¹ᵁ U.val
  have hg : UJ ≤ g ⁻¹ᵁ UI :=
    le_of_eq ((congrArg (fun a : J.subscheme ⟶ X => a ⁻¹ᵁ U.val)
      (Scheme.IdealSheafData.inclusion_subschemeι h)).symm)
  have hf : UK ≤ f ⁻¹ᵁ UJ :=
    le_of_eq ((congrArg (fun a : K.subscheme ⟶ X => a ⁻¹ᵁ U.val)
      (Scheme.IdealSheafData.inclusion_subschemeι k)).symm)
  have hl : UK ≤ l ⁻¹ᵁ UI :=
    le_of_eq ((congrArg (fun a : K.subscheme ⟶ X => a ⁻¹ᵁ U.val)
      (Scheme.IdealSheafData.inclusion_subschemeι (h.trans k))).symm)
  have he : f ≫ g = l := Scheme.IdealSheafData.inclusion_comp h k
  change g.appLE UI UJ hg ≫ f.appLE UJ UK hf = l.appLE UI UK hl
  have hApp (s t : K.subscheme ⟶ I.subscheme) (e : s = t)
      (hs : UK ≤ s ⁻¹ᵁ UI) (ht : UK ≤ t ⁻¹ᵁ UI) :
      s.appLE UI UK hs = t.appLE UI UK ht := by
    subst t
    rfl
  exact (Scheme.Hom.appLE_comp_appLE f g UI UJ UK hg hf).trans (hApp _ _ he _ hl)

theorem actual_closed_sup_disjoint_finite_iInf
    {X : Scheme.{u}} {ι : Type w} [Finite ι] (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (h : Pairwise (fun i j => J i ⊔ J j = ⊤)) :
    I ⊔ (⨅ i, J i) = ⨅ i, I ⊔ J i := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_iInf, Scheme.IdealSheafData.ideal_sup,
    iInf_apply, Pi.sup_apply]
  refine closed_quotient_sup_finite_intersection (I.ideal U) (fun i => (J i).ideal U) ?_
  intro i j hij
  exact congrArg (fun K : X.IdealSheafData => K.ideal U) (h hij)

end
end BiranII.ClosedSubschemeRestrictionComposition
