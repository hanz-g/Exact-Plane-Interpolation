import EPIPaperISexticOriginalCobleDVRSecondWPolynomialOverlap
import EPIPaperICobleWNativeBidegreeFrameIdentity
import EPIProductTwistLaurentBounds

/-! Derive the horizontal Laurent polynomial matching from actual
affine overlap maps and actual source/target frame changes on W.
The geometric inputs here are not identities between substituted
polynomials, but the original scheme and module maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeFramedCoefficientTransition EPI.ProductTwistLaurentBounds
open EPIPaperI.CobleWNativeBidegree
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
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

structure OriginalCobleWActualHorizontalFramedOverlap (d t h : ℕ) (P₀ P₁ : C K v d t) where
  U : (W K v).Opens
  h₀ : U ≤ P₀.U
  h₁ : U ≤ P₁.U
  chart : U.toScheme ≅ Spec (CommRingCat.of (HR K))
  left_over : chart.inv ≫ (W K v).homOfLE h₀ = Spec.map (CommRingCat.ofHom (lMap K)) ≫ P₀.affine.inv
  right_over : chart.inv ≫ (W K v).homOfLE h₁ = Spec.map (CommRingCat.ofHom (rMap K)) ≫ P₁.affine.inv
  y : (Γ(U.toScheme,⊤))ˣ
  y_value : affineChartGlobalCoordinates chart (↑y : Γ(U.toScheme,⊤)) = Polynomial.C (T (1 : ℤ))
  degree_eq : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ)
  source_frame : (aF K v P₁ h₁).hom = (O U.toScheme).globalSectionsSmul
    (↑(y^(-(20*(t : ℤ)))) : Γ(U.toScheme,⊤)) ≫ (aF K v P₀ h₀).hom
  target_frame : (bF K v P₁ h₁).hom = (O U.toScheme).globalSectionsSmul
    ((↑(y^(2*((d/6 : ℕ) : ℤ))) : Γ(U.toScheme,⊤)) *
      ((↑(y^(-(40*((d/6 : ℕ) : ℤ)))) : Γ(U.toScheme,⊤)) *
        (↑(y^(6*(d : ℤ))) : Γ(U.toScheme,⊤)))) ≫ (bF K v P₀ h₀).hom

private theorem horizontal_unit_power {U : (W K v).Opens}
    (e : U.toScheme ≅ Spec (CommRingCat.of (HR K))) (y : (Γ(U.toScheme,⊤))ˣ)
    (hy : affineChartGlobalCoordinates e (↑y : Γ(U.toScheme,⊤)) = Polynomial.C (T (1 : ℤ)))
    (h : ℕ) :
    affineChartGlobalCoordinates e (↑(y^(h : ℤ)) : Γ(U.toScheme,⊤)) = Polynomial.C (T (h : ℤ)) := by
  rw [zpow_natCast,Units.val_pow_eq_pow_val,map_pow,hy,← map_pow,LaurentPolynomial.T_pow,mul_one]

theorem originalCobleW_native_horizontal_laurent_match
    (d t h : ℕ) (P₀ P₁ : C K v d t)
    (Q : OriginalCobleWActualHorizontalFramedOverlap K v d t h P₀ P₁) (s : A K v t ⟶ B K v d) :
    (originalCobleActualWPolynomialReadback K v d t P₀ s).map Polynomial.toLaurent =
      (originalCobleActualWPolynomialReadback K v d t P₁ s).map (inversePolynomialCoordinate K) *
        Polynomial.C (T (h : ℤ)) := by
  let U := Q.U
  let m := (restrictFunctor U.ι).map s
  let a₀ := aF K v P₀ Q.h₀
  let a₁ := aF K v P₁ Q.h₁
  let b₀ := bF K v P₀ Q.h₀
  let b₁ := bF K v P₁ Q.h₁
  let c₀ : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a₀.hom ≫ m ≫ b₀.inv)
  let c₁ : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a₁.hom ≫ m ≫ b₁.inv)
  let e : Γ(U.toScheme,⊤) →+* HR K := affineChartGlobalCoordinates Q.chart
  have H := actual_horizontal_Hom_coefficient_of_native_bidegree m a₀ a₁ b₀ b₁ Q.y
    d (d/6) t c₀ c₁ Q.source_frame Q.target_frame
    (coefficient_comp_target_frame m a₀ b₀) (coefficient_comp_target_frame m a₁ b₁)
  rw [← Q.degree_eq] at H
  have he₀ : e c₀ = (lMap K) (originalCobleActualWPolynomialReadback K v d t P₀ s) :=
    originalCobleActualWPolynomialReadback_of_affine_overlap K v d t P₀ Q.h₀ Q.chart (lMap K) Q.left_over s
  have he₁ : e c₁ = (rMap K) (originalCobleActualWPolynomialReadback K v d t P₁ s) :=
    originalCobleActualWPolynomialReadback_of_affine_overlap K v d t P₁ Q.h₁ Q.chart (rMap K) Q.right_over s
  have hPower := horizontal_unit_power K v Q.chart Q.y Q.y_value h
  change (lMap K) (originalCobleActualWPolynomialReadback K v d t P₀ s) =
    (rMap K) (originalCobleActualWPolynomialReadback K v d t P₁ s) * Polynomial.C (T (h : ℤ))
  exact he₀.symm.trans ((congrArg e H).trans
    ((map_mul e c₁ (↑(Q.y^(h : ℤ)) : Γ(U.toScheme,⊤))).trans
      (congrArg₂ (· * ·) he₁ hPower)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
