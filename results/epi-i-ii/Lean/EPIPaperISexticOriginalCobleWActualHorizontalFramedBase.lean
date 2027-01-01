import EPIPaperISexticOriginalCobleDVRSecondWActualHorizontalLaurent

/-! Split the exact original horizontal framed-overlap record into
its existing geometric fields and two fixed, independently certified
frame-type accessors. The final record is the original record, not
a weakened interface or altered Laurent match. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeFramedCoefficientTransition EPI.ProductTwistLaurentBounds
open EPIPaperI.CobleWNativeBidegree
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
set_option autoImplicit false
set_option maxRecDepth 1600
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev A (t : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingSource K v t)
private abbrev B (d : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingTarget K v d (d/6))
private abbrev C (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev HR := (LaurentPolynomial K)[X]
private abbrev lMap : (K[X])[X] →+* HR K := Polynomial.mapRingHom Polynomial.toLaurent
private abbrev rMap : (K[X])[X] →+* HR K := Polynomial.mapRingHom (inversePolynomialCoordinate K)

private abbrev aF {d t : ℕ} (P : C K v d t) {U : (W K v).Opens} (h : U ≤ P.U) :=
  nativeDirectSubopenFrame h (A K v t) P.sourceFrame
private abbrev bF {d t : ℕ} (P : C K v d t) {U : (W K v).Opens} (h : U ≤ P.U) :=
  nativeDirectSubopenFrame h (B K v d) P.targetFrame

structure OriginalCobleWActualHorizontalFramedBase (d t h : ℕ) (P₀ P₁ : C K v d t) where
  U : (W K v).Opens
  h₀ : U ≤ P₀.U
  h₁ : U ≤ P₁.U
  chart : U.toScheme ≅ Spec (CommRingCat.of (HR K))
  left_over : chart.inv ≫ (W K v).homOfLE h₀ = Spec.map (CommRingCat.ofHom (lMap K)) ≫ P₀.affine.inv
  right_over : chart.inv ≫ (W K v).homOfLE h₁ = Spec.map (CommRingCat.ofHom (rMap K)) ≫ P₁.affine.inv
  y : (Γ(U.toScheme,⊤))ˣ
  y_value : affineChartGlobalCoordinates chart (↑y : Γ(U.toScheme,⊤)) = Polynomial.C (T (1 : ℤ))
  degree_eq : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)

def originalCobleWActualHorizontalBaseSourceFrameType
    (d t h : ℕ) (P₀ P₁ : C K v d t)
    (Q : OriginalCobleWActualHorizontalFramedBase K v d t h P₀ P₁) : Prop :=
  (aF K v P₁ Q.h₁).hom = (O Q.U.toScheme).globalSectionsSmul
    (↑(Q.y^(-(20*(t : ℤ)))) : Γ(Q.U.toScheme,⊤)) ≫ (aF K v P₀ Q.h₀).hom

def originalCobleWActualHorizontalBaseTargetFrameType
    (d t h : ℕ) (P₀ P₁ : C K v d t)
    (Q : OriginalCobleWActualHorizontalFramedBase K v d t h P₀ P₁) : Prop :=
  (bF K v P₁ Q.h₁).hom = (O Q.U.toScheme).globalSectionsSmul
    ((↑(Q.y^(2*((d/6 : ℕ) : ℤ))) : Γ(Q.U.toScheme,⊤)) *
      ((↑(Q.y^(-(40*((d/6 : ℕ) : ℤ)))) : Γ(Q.U.toScheme,⊤)) *
        (↑(Q.y^(6*(d : ℤ))) : Γ(Q.U.toScheme,⊤)))) ≫ (bF K v P₀ Q.h₀).hom

def originalCobleWActualHorizontalFramedOverlap_of_base
    (d t h : ℕ) (P₀ P₁ : C K v d t)
    (Q : OriginalCobleWActualHorizontalFramedBase K v d t h P₀ P₁)
    (hs : originalCobleWActualHorizontalBaseSourceFrameType K v d t h P₀ P₁ Q)
    (ht : originalCobleWActualHorizontalBaseTargetFrameType K v d t h P₀ P₁ Q) :
    OriginalCobleWActualHorizontalFramedOverlap K v d t h P₀ P₁ where
  U := Q.U
  h₀ := Q.h₀
  h₁ := Q.h₁
  chart := Q.chart
  left_over := Q.left_over
  right_over := Q.right_over
  y := Q.y
  y_value := Q.y_value
  degree_eq := Q.degree_eq
  source_frame := hs
  target_frame := ht

end EPIPaperISexticProj.E0AlgebraicSpecialization
