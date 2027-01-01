import EPIPaperICobleStandardBinaryProductLaurentMaps
import EPIPaperICobleStandardBinaryProductCells

/-! Actual adjacent product cell maps agree on the genuine Laurent
opens. Equality follows from the two literal ruling arrows via the
actual product pullback hom_ext, not from point-set agreement. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped AlgebraicGeometry Polynomial
universe u
variable (K : Type u) [CommRing K]
variable {W : Scheme.{u}} (py pz : W ⟶ standardBinaryProj K)
variable (h : IsPullback py pz (standardBinaryProjection K) (standardBinaryProjection K))
private abbrev c (i j : Fin 2) := standardBinaryProductCellArrow K py pz h i j
private abbrev CH (rev : Bool) := Spec.map (CommRingCat.ofHom (standardBinaryProductHorizontalLaurentMap K rev))
private abbrev CV (rev : Bool) := Spec.map (CommRingCat.ofHom (standardBinaryProductVerticalLaurentMap K rev))
private abbrev b (i : Fin 2) := standardBinaryPolynomialChartArrow K i

private theorem actual_binary_Laurent_adjacent (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (standardBinaryProductLaurentRow K false))≫b K i=
      Spec.map (CommRingCat.ofHom (standardBinaryProductLaurentRow K true))≫b K i.rev := by
  fin_cases i
  · exact standardBinaryPolynomialLaurentChart01 K
  · exact standardBinaryPolynomialLaurentChart10 K

theorem standardBinaryProductHorizontalLaurentArrow_eq (i j : Fin 2) :
    CH K false≫c K py pz h i j=CH K true≫c K py pz h i.rev j := by
  apply h.hom_ext
  · have hr (rev : Bool) (k l : Fin 2) :
        CH K rev≫c K py pz h k l≫py =
          Spec.map (CommRingCat.ofHom (Polynomial.C : LaurentPolynomial K→+*(LaurentPolynomial K)[X]))≫
          Spec.map (CommRingCat.ofHom (standardBinaryProductLaurentRow K rev))≫b K k := by
      rw [standardBinaryProductCellArrow_y,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp,
        standardBinaryProductHorizontalLaurentMap_y,CommRingCat.ofHom_comp,Spec.map_comp_assoc]
    calc
      _ = CH K false≫c K py pz h i j≫py := Category.assoc _ _ _
      _ = _ := (hr false i j).trans
        ((congrArg (Spec.map (CommRingCat.ofHom (Polynomial.C : LaurentPolynomial K→+*(LaurentPolynomial K)[X]))≫·)
          (actual_binary_Laurent_adjacent K i)).trans
            ((hr true i.rev j).symm.trans (Category.assoc _ _ _).symm))
  · have hr (rev : Bool) (k l : Fin 2) :
        CH K rev≫c K py pz h k l≫pz =
          Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (LaurentPolynomial.C : K→+*LaurentPolynomial K)))≫b K l := by
      rw [standardBinaryProductCellArrow_z,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp,
        standardBinaryProductHorizontalLaurentMap_z]
    exact (Category.assoc _ _ _).trans
      ((hr false i j).trans ((hr true i.rev j).symm.trans (Category.assoc _ _ _).symm))

theorem standardBinaryProductVerticalLaurentArrow_eq (i j : Fin 2) :
    CV K false≫c K py pz h i j=CV K true≫c K py pz h i j.rev := by
  apply h.hom_ext
  · have hr (rev : Bool) (k l : Fin 2) :
        CV K rev≫c K py pz h k l≫py =
          Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K[X] →+* LaurentPolynomial (K[X])))≫b K k := by
      rw [standardBinaryProductCellArrow_y,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp,
        standardBinaryProductVerticalLaurentMap_y]
    exact (Category.assoc _ _ _).trans
      ((hr false i j).trans ((hr true i j.rev).symm.trans (Category.assoc _ _ _).symm))
  · have hr (rev : Bool) (k l : Fin 2) :
        CV K rev≫c K py pz h k l≫pz =
          Spec.map (CommRingCat.ofHom (standardBinaryProductLaurentCoefficientMap K))≫
          Spec.map (CommRingCat.ofHom (standardBinaryProductLaurentRow K rev))≫b K l := by
      rw [standardBinaryProductCellArrow_z,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp,
        standardBinaryProductVerticalLaurentMap_z,CommRingCat.ofHom_comp,Spec.map_comp_assoc]
    calc
      _ = CV K false≫c K py pz h i j≫pz := Category.assoc _ _ _
      _ = _ := (hr false i j).trans
        ((congrArg (Spec.map (CommRingCat.ofHom (standardBinaryProductLaurentCoefficientMap K))≫·)
          (actual_binary_Laurent_adjacent K j)).trans
          ((hr true i j.rev).symm.trans (Category.assoc _ _ _).symm))

theorem standardBinaryProductHorizontalLaurentArrow_open (i j : Fin 2) :
    IsOpenImmersion (CH K false≫c K py pz h i j) := by
  let _ : IsOpenImmersion (CH K false) := standardBinaryProductHorizontalLaurentMap_open K
  exact IsOpenImmersion.comp _ _

theorem standardBinaryProductVerticalLaurentArrow_open (i j : Fin 2) :
    IsOpenImmersion (CV K false≫c K py pz h i j) := by
  let _ : IsOpenImmersion (CV K false) := standardBinaryProductVerticalLaurentMap_open K
  exact IsOpenImmersion.comp _ _

end EPIPaperI.CobleSecondBlowupChart
