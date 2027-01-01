import EPIPaperIActualOriginalTenCenterProjectiveSupportCover
import EPIPaperIOpenIdealRestriction
import EPISchemeComapWeightedProductAffineTarget

/-! Read the actual weighted pullback on any true affine open of the same
original preimage of X₀. Neither the blow-up nor its whole X₀ arm is assumed
affine. Only the original target chart is affine. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalX0WeightedComapAffineReadback

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OpenIdealRestriction (comap_finset_product_powers)
open EPI.SchemeComapWeightedProductAffineTarget (actual_comap_weighted_product_affine_target)

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Same affine-open ideal components of the two native global ideals, not
just an isomorphism of unrelated coordinate rings. The section-ring map used
to read back is exactly the appIso of the affine open inclusion. -/
theorem original_weighted_comap_ideal_on_X₀
    {K : Type u} [Field K] {Y : Scheme.{u}} {ι : Type v} [Fintype ι]
    (π : Y ⟶ originalPlane K) (a b : ι → K) (n : ι → ℕ)
    (V : Y.affineOpens) (hV : V.val ≤ π ⁻¹ᵁ originalOpen K) :
    ((∏ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap π).ideal V =
      (∏ i, ((originalPointX₀ (a i) (b i)).ker.comap π) ^ n i).ideal V := by
  let Z := V.val.toScheme
  let u := (originalOpen K).ι
  let j := V.val.ι
  let f := π.resLE (originalOpen K) V.val hV
  let _ : IsAffine (originalOpen K).toScheme := IsAffine.of_isIso (originalX₀ChartIso K).hom
  let _ : IsAffine Z := V.property
  let I : ι → (originalPlane K).IdealSheafData := fun i => (originalPointX₀ (a i) (b i)).ker
  let A : Y.IdealSheafData := (∏ i, I i ^ n i).comap π
  let B : Y.IdealSheafData := ∏ i, ((I i).comap π) ^ n i
  have hsq : f ≫ u = j ≫ π := π.resLE_comp_ι hV
  have hSquare (T : (originalPlane K).IdealSheafData) :
      (T.comap π).comap j = (T.comap u).comap f :=
    (Scheme.IdealSheafData.comap_comp T j π).symm.trans
      ((congrArg (fun g : Z ⟶ originalPlane K => T.comap g) hsq.symm).trans
        (Scheme.IdealSheafData.comap_comp T f u))
  have hBoth : A.comap j = B.comap j := by
    calc
      A.comap j = ((∏ i, I i ^ n i).comap u).comap f := hSquare _
      _ = (∏ i, ((I i).comap u) ^ n i).comap f :=
        congrArg (fun T : (originalOpen K).toScheme.IdealSheafData => T.comap f)
          (comap_finset_product_powers u Finset.univ I n)
      _ = ∏ i, (((I i).comap u).comap f) ^ n i :=
        actual_comap_weighted_product_affine_target f (fun i => (I i).comap u) n
      _ = ∏ i, (((I i).comap π).comap j) ^ n i :=
        Finset.prod_congr rfl (fun i _ =>
          congrArg (fun T : Z.IdealSheafData => T ^ n i) (hSquare (I i)).symm)
      _ = B.comap j :=
        (comap_finset_product_powers j Finset.univ (fun i => (I i).comap π) n).symm
  let O : Z.affineOpens := ⟨⊤, isAffineOpen_top Z⟩
  let V' : Y.affineOpens := ⟨j ''ᵁ O.val, O.property.image_of_isOpenImmersion j⟩
  let ρ := (j.appIso O.val).inv.hom
  have hρ : Function.Surjective ρ :=
    (ConcreteCategory.bijective_of_isIso (j.appIso O.val).inv).2
  have hApp (T : Y.IdealSheafData) : (T.comap j).ideal O = (T.ideal V').comap ρ :=
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion T j O
  have hEq : A.ideal V' = B.ideal V' :=
    (Ideal.comap_injective_of_surjective ρ hρ)
      ((hApp A).symm.trans
        ((congrArg (fun T : Z.IdealSheafData => T.ideal O) hBoth).trans (hApp B)))
  have hV' : V' = V := Subtype.ext V.val.ι_image_top
  exact Eq.mp (congrArg (fun U : Y.affineOpens => A.ideal U = B.ideal U) hV') hEq

end EPIPaperI.OriginalX0WeightedComapAffineReadback
