import EPIPaperICobleStandardBinaryLaurentPolynomialEquiv
import EPIPaperICobleStandardBinaryPolynomialProduct

/-! True adjacent polynomial chart arrows agree on the actual Laurent
coordinate in either orientation.  The two coefficient maps are
literal toLaurent and invert∘toLaurent. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (D : Type u) [CommRing D]
abbrev standardBinaryLaurentPolynomialReverse : D[X] →+* LaurentPolynomial D :=
  (LaurentPolynomial.invert (R := D)).toRingEquiv.toRingHom.comp Polynomial.toLaurent

private def e (i : Fin 2) : standardBinaryChartRing D i ≃+* D[X] :=
  RingEquiv.ofBijective (standardBinaryDehom D i)
    ⟨(standardBinaryHomogenize_leftInverse D i).injective,
      (standardBinaryHomogenize_rightInverse D i).surjective⟩

theorem standardBinaryPolynomialLaurentChart01 :
    Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D))≫
      standardBinaryPolynomialChartArrow D 0 =
    Spec.map (CommRingCat.ofHom (standardBinaryLaurentPolynomialReverse D))≫
      standardBinaryPolynomialChartArrow D 1 := by
  obtain ⟨k,h₀,h₁⟩ := standardBinaryProj_intersection_bothLaurentProjections D (e D 0) (e D 1)
    (standardBinaryDehom_coeff D 0) (standardBinaryDehom_coeff D 1)
    (standardBinaryDehom_rev D 0) (standardBinaryDehom_rev D 1)
  let E := standardBinaryLaurentPolynomialEquiv D
  let p := Spec.map (CommRingCat.ofHom E.toRingHom)≫k.hom
  let f := standardBinaryChartArrow D 0
  let g := standardBinaryChartArrow D 1
  have hL : p≫pullback.fst f g =
      Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D))≫
      Spec.map (CommRingCat.ofHom (e D 0).toRingHom) := by
    have hE : (CommRingCat.ofHom (algebraMap (D[X]) (standardBinaryLaurentRing D)))≫CommRingCat.ofHom E.toRingHom =
        CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D) :=
      CommRingCat.hom_ext (RingHom.ext (standardBinaryLaurentPolynomialEquiv_forward D))
    change (Spec.map (CommRingCat.ofHom E.toRingHom)≫k.hom)≫pullback.fst f g=_
    rw [Category.assoc,h₀,← Spec.map_comp_assoc,hE]
  have hR : p≫pullback.snd f g =
      Spec.map (CommRingCat.ofHom (standardBinaryLaurentPolynomialReverse D))≫
      Spec.map (CommRingCat.ofHom (e D 1).toRingHom) := by
    have hE : CommRingCat.ofHom (standardBinaryLaurentReverse D)≫CommRingCat.ofHom E.toRingHom =
        CommRingCat.ofHom (standardBinaryLaurentPolynomialReverse D) :=
      CommRingCat.hom_ext (standardBinaryLaurentPolynomialEquiv_reverse D)
    change (Spec.map (CommRingCat.ofHom E.toRingHom)≫k.hom)≫pullback.snd f g=_
    rw [Category.assoc,h₁,← Spec.map_comp_assoc,hE]
  change Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D))≫
    Spec.map (CommRingCat.ofHom (e D 0).toRingHom)≫f =
    Spec.map (CommRingCat.ofHom (standardBinaryLaurentPolynomialReverse D))≫
    Spec.map (CommRingCat.ofHom (e D 1).toRingHom)≫g
  calc
    _ = (p≫pullback.fst f g)≫f := (Category.assoc _ _ _).symm.trans (congrArg (·≫f) hL.symm)
    _ = p≫pullback.fst f g≫f := Category.assoc _ _ _
    _ = p≫pullback.snd f g≫g := congrArg (p≫·) pullback.condition
    _ = (p≫pullback.snd f g)≫g := (Category.assoc _ _ _).symm
    _ = _ := (congrArg (·≫g) hR).trans (Category.assoc _ _ _)

theorem standardBinaryPolynomialLaurentChart10 :
    Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D))≫
      standardBinaryPolynomialChartArrow D 1 =
    Spec.map (CommRingCat.ofHom (standardBinaryLaurentPolynomialReverse D))≫
      standardBinaryPolynomialChartArrow D 0 := by
  let u := CommRingCat.ofHom (LaurentPolynomial.invert (R := D)).toRingEquiv.toRingHom
  let f := CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D)
  let g := CommRingCat.ofHom (standardBinaryLaurentPolynomialReverse D)
  have hf : f≫u=g := rfl
  have hg : g≫u=f := CommRingCat.hom_ext (RingHom.ext (fun p => LaurentPolynomial.involutive_invert
    (Polynomial.toLaurent p)))
  have H := congrArg (Spec.map u≫·) (standardBinaryPolynomialLaurentChart01 D)
  change Spec.map u≫Spec.map f≫standardBinaryPolynomialChartArrow D 0 =
    Spec.map u≫Spec.map g≫standardBinaryPolynomialChartArrow D 1 at H
  rw [← Spec.map_comp_assoc,← Spec.map_comp_assoc,hf,hg] at H
  exact H.symm

end EPIPaperI.CobleSecondBlowupChart
