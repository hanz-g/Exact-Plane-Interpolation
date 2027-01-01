import EPIPaperISexticOriginalCobleWActualHorizontalFramedBase

/-! Construct the source-frame accessor at the literal geometric
Base record. The actual frame equation is already provided at the
primitive U, h₀, h₁, y, so no dependent projection of complex frames
needs to be elaborated at the actual specialization. -/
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
theorem original_Coble_W_horizontal_base_source_frame_of_constructor
    (d t h : ℕ) (P₀ P₁ : C K v d t)
    (U : (W K v).Opens)
    (h₀ : U ≤ P₀.U) (h₁ : U ≤ P₁.U)
    (chart : U.toScheme ≅ Spec (CommRingCat.of (HR K)))
    (left_over : chart.inv ≫ (W K v).homOfLE h₀ = Spec.map (CommRingCat.ofHom (lMap K)) ≫ P₀.affine.inv)
    (right_over : chart.inv ≫ (W K v).homOfLE h₁ = Spec.map (CommRingCat.ofHom (rMap K)) ≫ P₁.affine.inv)
    (y : (Γ(U.toScheme,⊤))ˣ)
    (y_value : affineChartGlobalCoordinates chart (↑y : Γ(U.toScheme,⊤)) = Polynomial.C (T (1 : ℤ)))
    (degree_eq : (h : ℤ) = 6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (hs : (aF K v P₁ h₁).hom = (O U.toScheme).globalSectionsSmul
      (↑(y^(-(20*(t : ℤ)))) : Γ(U.toScheme,⊤)) ≫ (aF K v P₀ h₀).hom) :
    originalCobleWActualHorizontalBaseSourceFrameType K v d t h P₀ P₁
      ⟨U,h₀,h₁,chart,left_over,right_over,y,y_value,degree_eq⟩ :=
  hs

end EPIPaperISexticProj.E0AlgebraicSpecialization
