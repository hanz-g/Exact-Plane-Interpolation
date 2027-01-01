import EPIPaperICobleStandardBinaryProjPolynomialChart
import EPIPaperICobleStandardBinaryProjCoefficient
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.PolynomialAlgebra

/-! Genuine polynomial binary chart and Spec product of two affine
lines. Keep the scalar ring R general before specializing R=K[X],
so the two distinct polynomial injections are not conflated. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
universe u
variable (K : Type u) [CommRing K]

def standardBinaryPolynomialChartArrow (i : Fin 2) :
    Spec (CommRingCat.of K[X]) ⟶ standardBinaryProj K :=
  Spec.map (CommRingCat.ofHom (standardBinaryDehom K i))≫standardBinaryChartArrow K i

private theorem standardBinaryDehom_isIso (i : Fin 2) :
    IsIso (CommRingCat.ofHom (standardBinaryDehom K i)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(standardBinaryHomogenize_leftInverse K i).injective,
      (standardBinaryHomogenize_rightInverse K i).surjective⟩

instance standardBinaryPolynomialChartArrow_open (i : Fin 2) :
    IsOpenImmersion (standardBinaryPolynomialChartArrow K i) := by
  let f := CommRingCat.ofHom (standardBinaryDehom K i)
  let _ : IsIso f := standardBinaryDehom_isIso K i
  let _ : IsOpenImmersion (Spec.map f) := inferInstance
  exact IsOpenImmersion.comp (Spec.map f) (standardBinaryChartArrow K i)

theorem standardBinaryPolynomialChartArrow_range (i : Fin 2) :
    (standardBinaryPolynomialChartArrow K i).opensRange =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K) (MvPolynomial.X i) := by
  let f := CommRingCat.ofHom (standardBinaryDehom K i)
  let _ : IsIso f := standardBinaryDehom_isIso K i
  exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map f) (standardBinaryChartArrow K i)).trans
    (Proj.opensRange_awayι _ _ (standardBinaryVar_mem K i) (by decide : 0<1))

theorem standardBinaryPolynomialChartArrow_over (i : Fin 2) :
    standardBinaryPolynomialChartArrow K i≫standardBinaryProjection K =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) := by
  let F := CommRingCat.ofHom (standardBinaryDehom K i)
  let h := CommRingCat.ofHom (algebraMap K (standardBinaryChartRing K i))
  change (Spec.map F≫standardBinaryChartArrow K i)≫standardBinaryProjection K=_
  have hC : h≫F=CommRingCat.ofHom (Polynomial.C : K →+* K[X]) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (standardBinaryDehom_coeff K i)
  calc
    _ = Spec.map F≫standardBinaryChartArrow K i≫standardBinaryProjection K := Category.assoc _ _ _
    _ = Spec.map F≫Spec.map h := congrArg (Spec.map F≫·) (standardBinaryChartArrow_over K i)
    _ = Spec.map (h≫F) := (Spec.map_comp h F).symm
    _ = _ := congrArg Spec.map hC

theorem standardBinaryPolynomialScalarProduct_cartesian
    (R : Type u) [CommRing R] [Algebra K R] :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K R))))
      (Spec.map (CommRingCat.ofHom (algebraMap K R)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K R K[X] R[X])

theorem standardBinaryPolynomialProduct_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.C : K[X] →+* (K[X])[X])))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : K →+* K[X]))))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) :=
  standardBinaryPolynomialScalarProduct_cartesian K K[X]

end EPIPaperI.CobleSecondBlowupChart
