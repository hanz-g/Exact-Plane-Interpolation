import EPIPaperISexticOriginalCobleDVRSecondWPolynomialOverlap
import EPIPaperICobleWNativeBidegreeFrameIdentity

/-! Derive the vertical Laurent matching from the real original
W affine overlap and literal native vertical frame changes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeFramedCoefficientTransition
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
private abbrev VR := LaurentPolynomial (K[X])
private abbrev lMap : (K[X])[X] →+* VR K := Polynomial.toLaurent
private abbrev rMap : (K[X])[X] →+* VR K :=
  ((LaurentPolynomial.invert (R := K[X])).toRingEquiv.toRingHom).comp Polynomial.toLaurent

private abbrev aF {d t : ℕ} (P : C K v d t) {U : (W K v).Opens} (h : U ≤ P.U) :=
  nativeDirectSubopenFrame h (A K v t) P.sourceFrame
private abbrev bF {d t : ℕ} (P : C K v d t) {U : (W K v).Opens} (h : U ≤ P.U) :=
  nativeDirectSubopenFrame h (B K v d) P.targetFrame

structure OriginalCobleWActualVerticalFramedOverlap (d t : ℕ) (P₀ P₁ : C K v d t) where
  U : (W K v).Opens
  h₀ : U ≤ P₀.U
  h₁ : U ≤ P₁.U
  chart : U.toScheme ≅ Spec (CommRingCat.of (VR K))
  left_over : chart.inv ≫ (W K v).homOfLE h₀ = Spec.map (CommRingCat.ofHom (lMap K)) ≫ P₀.affine.inv
  right_over : chart.inv ≫ (W K v).homOfLE h₁ = Spec.map (CommRingCat.ofHom (rMap K)) ≫ P₁.affine.inv
  z : (Γ(U.toScheme,⊤))ˣ
  z_value : affineChartGlobalCoordinates chart (↑z : Γ(U.toScheme,⊤)) = T (1 : ℤ)
  source_frame : (aF K v P₁ h₁).hom = (aF K v P₀ h₀).hom
  target_frame : (bF K v P₁ h₁).hom = (O U.toScheme).globalSectionsSmul
    (↑(z^(d/6)) : Γ(U.toScheme,⊤)) ≫ (bF K v P₀ h₀).hom

private theorem vertical_unit_power {U : (W K v).Opens}
    (e : U.toScheme ≅ Spec (CommRingCat.of (VR K))) (z : (Γ(U.toScheme,⊤))ˣ)
    (hz : affineChartGlobalCoordinates e (↑z : Γ(U.toScheme,⊤)) = T (1 : ℤ))
    (q : ℕ) :
    affineChartGlobalCoordinates e (↑(z^q) : Γ(U.toScheme,⊤)) = T (q : ℤ) := by
  rw [Units.val_pow_eq_pow_val,map_pow,hz,LaurentPolynomial.T_pow,mul_one]

theorem originalCobleW_native_vertical_laurent_match
    (d t : ℕ) (P₀ P₁ : C K v d t)
    (Q : OriginalCobleWActualVerticalFramedOverlap K v d t P₀ P₁) (s : A K v t ⟶ B K v d) :
    (originalCobleActualWPolynomialReadback K v d t P₀ s).toLaurent =
      LaurentPolynomial.invert (originalCobleActualWPolynomialReadback K v d t P₁ s).toLaurent *
        T ((d/6 : ℕ) : ℤ) := by
  let U := Q.U
  let m := (restrictFunctor U.ι).map s
  let a₀ := aF K v P₀ Q.h₀
  let a₁ := aF K v P₁ Q.h₁
  let b₀ := bF K v P₀ Q.h₀
  let b₁ := bF K v P₁ Q.h₁
  let c₀ : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a₀.hom ≫ m ≫ b₀.inv)
  let c₁ : Γ(U.toScheme,⊤) := (O U.toScheme).unitHomEquivTop (a₁.hom ≫ m ≫ b₁.inv)
  let e : Γ(U.toScheme,⊤) →+* VR K := affineChartGlobalCoordinates Q.chart
  have H := actual_vertical_Hom_coefficient_of_native_bidegree m a₀ a₁ b₀ b₁ Q.z
    (d/6) c₀ c₁ Q.source_frame Q.target_frame
    (coefficient_comp_target_frame m a₀ b₀) (coefficient_comp_target_frame m a₁ b₁)
  have he₀ : e c₀ = (lMap K) (originalCobleActualWPolynomialReadback K v d t P₀ s) :=
    originalCobleActualWPolynomialReadback_of_affine_overlap K v d t P₀ Q.h₀ Q.chart (lMap K) Q.left_over s
  have he₁ : e c₁ = (rMap K) (originalCobleActualWPolynomialReadback K v d t P₁ s) :=
    originalCobleActualWPolynomialReadback_of_affine_overlap K v d t P₁ Q.h₁ Q.chart (rMap K) Q.right_over s
  have hPower := vertical_unit_power K v Q.chart Q.z Q.z_value (d/6)
  change (lMap K) (originalCobleActualWPolynomialReadback K v d t P₀ s) =
    (rMap K) (originalCobleActualWPolynomialReadback K v d t P₁ s) * T ((d/6 : ℕ) : ℤ)
  exact he₀.symm.trans ((congrArg e H).trans
    ((map_mul e c₁ (↑(Q.z^(d/6)) : Γ(U.toScheme,⊤))).trans
      (congrArg₂ (· * ·) he₁ hPower)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
