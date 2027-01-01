import EPIPaperICobleStandardBinaryPolynomialLaurentArrows

/-! Literal horizontal and vertical Laurent maps for the two-variable
polynomial cell. Both coordinate injections and the true forward open
immersions are computed before any W frame or section comparison. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [CommRing K]
abbrev standardBinaryProductLaurentRow (K : Type u) [CommRing K] (rev : Bool) :
    K[X] →+* LaurentPolynomial K :=
  if rev then standardBinaryLaurentPolynomialReverse K else Polynomial.toLaurent

abbrev standardBinaryProductHorizontalLaurentMap (rev : Bool) :
    (K[X])[X] →+* (LaurentPolynomial K)[X] :=
  Polynomial.mapRingHom (standardBinaryProductLaurentRow K rev)
abbrev standardBinaryProductVerticalLaurentMap (rev : Bool) :
    (K[X])[X] →+* LaurentPolynomial (K[X]) :=
  standardBinaryProductLaurentRow (K[X]) rev
abbrev standardBinaryProductLaurentCoefficientMap :
    LaurentPolynomial K →+* LaurentPolynomial (K[X]) :=
  AddMonoidAlgebra.mapRingHom ℤ (Polynomial.C : K →+* K[X])

theorem standardBinaryProductLaurentRow_C (rev : Bool) (a : K) :
    standardBinaryProductLaurentRow K rev (Polynomial.C a)=LaurentPolynomial.C a := by
  cases rev
  · exact Polynomial.toLaurent_C _
  · exact (congrArg LaurentPolynomial.invert (Polynomial.toLaurent_C a)).trans (LaurentPolynomial.invert_C a)

theorem standardBinaryProductLaurentRow_X (rev : Bool) :
    standardBinaryProductLaurentRow K rev Polynomial.X = LaurentPolynomial.T (if rev then -1 else 1) := by
  cases rev
  · exact Polynomial.toLaurent_X
  · exact (congrArg LaurentPolynomial.invert Polynomial.toLaurent_X).trans (LaurentPolynomial.invert_T 1)

theorem standardBinaryProductLaurentCoefficientMap_C (a : K) :
    standardBinaryProductLaurentCoefficientMap K (LaurentPolynomial.C a)=LaurentPolynomial.C (Polynomial.C a) :=
  AddMonoidAlgebra.mapRingHom_single (Polynomial.C : K →+* K[X]) (0 : ℤ) a
theorem standardBinaryProductLaurentCoefficientMap_T (n : ℤ) :
    standardBinaryProductLaurentCoefficientMap K (LaurentPolynomial.T n)=LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapRingHom ℤ (Polynomial.C : K→+*K[X]) (AddMonoidAlgebra.single n (1 : K))=AddMonoidAlgebra.single n (1 : K[X])
  rw [AddMonoidAlgebra.mapRingHom_single,map_one]

theorem standardBinaryProductHorizontalLaurentMap_y (rev : Bool) :
    (standardBinaryProductHorizontalLaurentMap K rev).comp
      (Polynomial.C : K[X]→+*(K[X])[X]) =
        Polynomial.C.comp (standardBinaryProductLaurentRow K rev) :=
  RingHom.ext (fun _ => Polynomial.map_C _)

theorem standardBinaryProductHorizontalLaurentMap_z (rev : Bool) :
    (standardBinaryProductHorizontalLaurentMap K rev).comp (Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) =
      Polynomial.mapRingHom (LaurentPolynomial.C : K→+*LaurentPolynomial K) := by
  apply Polynomial.ringHom_ext
  · intro a
    change Polynomial.map (standardBinaryProductLaurentRow K rev) (Polynomial.map (Polynomial.C : K→+*K[X]) (Polynomial.C a)) =
      Polynomial.map (LaurentPolynomial.C : K→+*LaurentPolynomial K) (Polynomial.C a)
    rw [Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,standardBinaryProductLaurentRow_C]
  · change Polynomial.map (standardBinaryProductLaurentRow K rev) (Polynomial.map (Polynomial.C : K→+* K[X]) Polynomial.X)=Polynomial.map (LaurentPolynomial.C : K→+* LaurentPolynomial K) Polynomial.X
    rw [Polynomial.map_X,Polynomial.map_X,Polynomial.map_X]

theorem standardBinaryProductVerticalLaurentMap_y (rev : Bool) :
    (standardBinaryProductVerticalLaurentMap K rev).comp (Polynomial.C : K[X]→+*(K[X])[X]) =
      LaurentPolynomial.C :=
  RingHom.ext (standardBinaryProductLaurentRow_C (K[X]) rev)

theorem standardBinaryProductVerticalLaurentMap_z (rev : Bool) :
    (standardBinaryProductVerticalLaurentMap K rev).comp (Polynomial.mapRingHom (Polynomial.C : K→+*K[X])) =
      (standardBinaryProductLaurentCoefficientMap K).comp (standardBinaryProductLaurentRow K rev) := by
  apply Polynomial.ringHom_ext
  · intro a
    change standardBinaryProductLaurentRow (K[X]) rev (Polynomial.map (Polynomial.C : K→+*K[X]) (Polynomial.C a)) =
      standardBinaryProductLaurentCoefficientMap K (standardBinaryProductLaurentRow K rev (Polynomial.C a))
    rw [Polynomial.map_C,standardBinaryProductLaurentRow_C,standardBinaryProductLaurentRow_C,standardBinaryProductLaurentCoefficientMap_C]
  · change (standardBinaryProductLaurentRow (K[X]) rev (Polynomial.map (Polynomial.C : K→+*K[X]) Polynomial.X))=
      standardBinaryProductLaurentCoefficientMap K (standardBinaryProductLaurentRow K rev Polynomial.X)
    rw [Polynomial.map_X,standardBinaryProductLaurentRow_X,standardBinaryProductLaurentRow_X,standardBinaryProductLaurentCoefficientMap_T]

private theorem actual_toLaurent_open (D : Type u) [CommRing D] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D))) := by
  let E := standardBinaryLaurentPolynomialEquiv D
  let f := CommRingCat.ofHom (algebraMap D[X] (standardBinaryLaurentRing D))
  let g := CommRingCat.ofHom E.toRingEquiv.toRingHom
  let _ : IsOpenImmersion (Spec.map f) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of D[X]) (Polynomial.X : D[X])
  let _ : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr E.bijective
  have hf : f≫g=CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (standardBinaryLaurentPolynomialEquiv_forward D)
  have he : Spec.map (CommRingCat.ofHom (Polynomial.toLaurent : D[X] →+* LaurentPolynomial D))=Spec.map g≫Spec.map f :=
    (congrArg Spec.map hf).symm.trans (Spec.map_comp f g)
  let _ : IsOpenImmersion (Spec.map g) := inferInstance
  have hOpen : IsOpenImmersion (Spec.map g≫Spec.map f) := IsOpenImmersion.comp (Spec.map g) (Spec.map f)
  exact (congrArg (fun u : Spec (CommRingCat.of (LaurentPolynomial D)) ⟶ Spec (CommRingCat.of D[X]) => IsOpenImmersion u) he).mpr hOpen

theorem standardBinaryProductHorizontalLaurentMap_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (standardBinaryProductHorizontalLaurentMap K false))) := by
  let _ : Algebra K[X] (LaurentPolynomial K) := (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K).toAlgebra
  have h := standardBinaryPolynomialScalarProduct_cartesian (K[X]) (LaurentPolynomial K)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h (actual_toLaurent_open K)

theorem standardBinaryProductVerticalLaurentMap_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (standardBinaryProductVerticalLaurentMap K false))) :=
  actual_toLaurent_open (K[X])

end EPIPaperI.CobleSecondBlowupChart
