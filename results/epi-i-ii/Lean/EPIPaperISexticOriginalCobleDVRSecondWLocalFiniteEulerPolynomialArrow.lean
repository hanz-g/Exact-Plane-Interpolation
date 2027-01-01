import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection
import EPIPaperICobleStandardBinaryFiniteEulerPolynomialArrow

/-! The actual ordered corrected g-chart, with its very same e₁,
maps to the literal finite Euler polynomial chart via the true ring
shear. This is an actual scheme arrow comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j (U : (Y K v).affineOpens) := (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom

private theorem native_ordered_dehom_right (U : (Y K v).affineOpens)
    (t s : actualReesIndex (I K v U)) (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) :
    R.u₁.toRingHom=standardBinaryDehom (D K v U) 1 := by
  let b := standardBinaryHomogenizeChart (D K v U) 1
  have h : R.u₁.toRingHom.comp b=RingHom.id ((D K v U)[X]) := by
    apply Polynomial.ringHom_ext
    · intro c
      change R.u₁ (b (Polynomial.C c))=Polynomial.C c
      exact (congrArg R.u₁ (Polynomial.eval₂_C _ _)).trans (R.u₁C c)
    · change R.u₁ (b Polynomial.X)=Polynomial.X
      exact (congrArg R.u₁ (Polynomial.eval₂_X _ _)).trans R.u₁X
  apply RingHom.ext
  intro x
  have h' := RingHom.congr_fun h (standardBinaryDehom (D K v U) 1 x)
  change R.u₁ (b (standardBinaryDehom (D K v U) 1 x))=standardBinaryDehom (D K v U) 1 x at h'
  exact (congrArg R.u₁ ((standardBinaryHomogenize_leftInverse (D K v U) 1 x).symm)).trans h'

theorem originalCobleDVRSecondW_localEuler_corrected_g_polynomial_arrow
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
    nativeExceptionalFibreChart (I K v U) s≫j K v U≫originalCobleDVRSecondW_localEulerProjection K v U t s R δ=
      Spec.map (CommRingCat.ofHom R.e₁.symm.toRingHom)≫
        Spec.map (CommRingCat.ofHom (standardBinaryFiniteEulerPolynomialMap K (D K v U) δ))≫
        standardBinaryPolynomialChartArrow K 0 := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let a := nativeExceptionalFibreChart (I K v U) s
  let H := standardBinaryEulerChangeIso (D K v U) δ
  let f := standardBinaryScalarProjection K (D K v U)
  let p := Spec.map (CommRingCat.ofHom R.e₁.symm.toRingHom)
  let c := standardBinaryChartArrow (D K v U) 1
  let b := Spec.map (CommRingCat.ofHom (standardBinaryDehom (D K v U) 1))
  have hU : (exceptionalBinaryChartIso R.e₁ R.u₁).hom=p≫b := by
    change p≫Spec.map (CommRingCat.ofHom R.u₁.toRingHom)=_
    exact congrArg (fun k => p≫Spec.map (CommRingCat.ofHom k)) (native_ordered_dehom_right K v U t s R)
  have hR : a≫j K v U≫R.E.hom=p≫standardBinaryPolynomialChartArrow (D K v U) 1 :=
    R.right_eq.trans ((congrArg (·≫c) hU).trans (Category.assoc _ _ _))
  change a≫j K v U≫R.E.hom≫H.hom≫f=_
  calc
    _ = (a≫j K v U≫R.E.hom)≫H.hom≫f := by simp only [Category.assoc]
    _ = (p≫standardBinaryPolynomialChartArrow (D K v U) 1)≫H.hom≫f :=
      congrArg (fun g => g≫H.hom≫f) hR
    _ = p≫standardBinaryPolynomialChartArrow (D K v U) 1≫H.hom≫f := Category.assoc _ _ _
    _ = _ := congrArg (p≫·) (standardBinaryFiniteEulerPolynomialChartArrow K (D K v U) δ)

end EPIPaperISexticProj.E0AlgebraicSpecialization
