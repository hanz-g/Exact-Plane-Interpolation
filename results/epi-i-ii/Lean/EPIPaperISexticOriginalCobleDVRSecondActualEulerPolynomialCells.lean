import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperICobleStandardBinaryProductCellRange

/-! The four polynomial cells of the genuine original W, with both
actual original ruling arrows and original K scalar. The product square
over binary normalization is transported across the *existing*
original Γ iso; no substituted curve or product surface. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K

abbrev originalCobleDVRSecondActualEulerBaseProjection : W K ⟶ standardBinaryProj K :=
  q K≫(e K).hom

theorem originalCobleDVRSecondActualEulerBinaryProduct_cartesian :
    IsPullback (originalCobleDVRSecondActualEulerBaseProjection K) (pz K)
      (standardBinaryProjection K) (standardBinaryProjection K) :=
  (originalCobleDVRSecondActualEulerProjection_cartesian K).of_iso (Iso.refl _) (e K) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (originalCobleDVRSecondEulerGammaToK_is_original_binary_coefficient K (v K)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem originalCobleDVRSecondActualEulerBaseProjection_over_K :
    originalCobleDVRSecondActualEulerBaseProjection K≫standardBinaryProjection K=
      originalCobleSecondWToK K (v K) := by
  change (q K≫(e K).hom)≫standardBinaryProjection K=_
  calc
    _ = q K≫(e K).hom≫standardBinaryProjection K := Category.assoc _ _ _
    _ = q K≫originalCobleDVRSecondEulerGammaToK K (v K) :=
      congrArg (q K≫·) (originalCobleDVRSecondEulerGammaToK_is_original_binary_coefficient K (v K)).symm
    _ = _ := (originalCobleDVRSecondWActualToK_via_original_Gamma K (v K)).symm

def originalCobleDVRSecondActualEulerPolynomialCell (i j : Fin 2) :
    Spec (CommRingCat.of ((K[X])[X])) ⟶ W K :=
  standardBinaryProductCellArrow K (originalCobleDVRSecondActualEulerBaseProjection K) (pz K)
    (originalCobleDVRSecondActualEulerBinaryProduct_cartesian K) i j

instance originalCobleDVRSecondActualEulerPolynomialCell_open (i j : Fin 2) :
    IsOpenImmersion (originalCobleDVRSecondActualEulerPolynomialCell K i j) :=
  standardBinaryProductCellArrow_open K _ _ _ i j

theorem originalCobleDVRSecondActualEulerPolynomialCell_y (i j : Fin 2) :
    originalCobleDVRSecondActualEulerPolynomialCell K i j≫originalCobleDVRSecondActualEulerBaseProjection K =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K[X] →+* (K[X])[X]))≫standardBinaryPolynomialChartArrow K i :=
  standardBinaryProductCellArrow_y K _ _ _ i j

theorem originalCobleDVRSecondActualEulerPolynomialCell_z (i j : Fin 2) :
    originalCobleDVRSecondActualEulerPolynomialCell K i j≫pz K =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : K →+* K[X])))≫
        standardBinaryPolynomialChartArrow K j :=
  standardBinaryProductCellArrow_z K _ _ _ i j

theorem originalCobleDVRSecondActualEulerPolynomialCell_range (i j : Fin 2) :
    (originalCobleDVRSecondActualEulerPolynomialCell K i j).opensRange =
      (originalCobleDVRSecondActualEulerBaseProjection K)⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K) ⊓
      (pz K)⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X j : Poly K) :=
  standardBinaryProductCellArrow_range K _ _ _ i j

theorem originalCobleDVRSecondActualEulerPolynomialCell_over_K (i j : Fin 2) :
    originalCobleDVRSecondActualEulerPolynomialCell K i j≫originalCobleSecondWToK K (v K) =
      Spec.map (CommRingCat.ofHom (algebraMap K ((K[X])[X]))) := by
  let p := originalCobleDVRSecondActualEulerPolynomialCell K i j
  let y := originalCobleDVRSecondActualEulerBaseProjection K
  let s := CommRingCat.ofHom (Polynomial.C : K →+* K[X])
  let t := CommRingCat.ofHom (Polynomial.C : K[X] →+* (K[X])[X])
  calc
    _ = (p≫y)≫standardBinaryProjection K :=
      (congrArg (p≫·) (originalCobleDVRSecondActualEulerBaseProjection_over_K K).symm).trans (Category.assoc _ _ _).symm
    _ = (Spec.map t≫standardBinaryPolynomialChartArrow K i)≫standardBinaryProjection K :=
      congrArg (·≫standardBinaryProjection K) (originalCobleDVRSecondActualEulerPolynomialCell_y K i j)
    _ = Spec.map t≫(standardBinaryPolynomialChartArrow K i≫standardBinaryProjection K) := Category.assoc _ _ _
    _ = Spec.map t≫Spec.map s := congrArg (Spec.map t≫·) (standardBinaryPolynomialChartArrow_over K i)
    _ = Spec.map (s≫t) := (Spec.map_comp s t).symm
    _ = _ := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
