import EPIPaperISexticOriginalCobleDVRSecondActualEulerAllLaurentModelUnits
import EPIActualAffineRefinementCoefficientNaturality

/-! Signed actual named twist powers on the entire original Euler
Laurent overlaps, independent of the extending target. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules LaurentPolynomial
open EPI.ActualAffineChartGlobalCoordinates EPI.ActualAffineRefinementCoefficientNaturality
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev H (i j : Fin 2) := originalActualEulerSeamHOpen K i j
private abbrev V (i j : Fin 2) := originalActualEulerSeamVOpen K i j
private abbrev EH (i j : Fin 2) := originalActualEulerSeamHChart K i j
private abbrev EV (i j : Fin 2) := originalActualEulerSeamVChart K i j

omit [CharZero K] [IsAlgClosed K] in
private theorem horizontal_signed_power {A : Type u} [CommRing A]
    (r : A →+* (LaurentPolynomial K)[X]) (w : Aˣ)
    (hw : r (↑w : A)=Polynomial.C (T (1:ℤ))) (h : ℤ) :
    r (↑(w^h) : A)=Polynomial.C (T h) := by
  have hInv : r (↑w⁻¹ : A)=Polynomial.C (T (-1:ℤ)) := by
    have hmul : Polynomial.C (T (1:ℤ) : LaurentPolynomial K)*r (↑w⁻¹ : A)=1 :=
      (congrArg (fun z => z*r (↑w⁻¹ : A)) hw.symm).trans
        ((map_mul r (↑w : A) (↑w⁻¹ : A)).symm.trans
          ((congrArg r (Units.mul_inv w)).trans (map_one r)))
    have hT : (T (1:ℤ) : LaurentPolynomial K)*T (-1)=1 :=
      (LaurentPolynomial.T_add 1 (-1)).symm.trans (by rw [show (1:ℤ)+(-1)=0 by decide,LaurentPolynomial.T_zero])
    have hmul' : (Polynomial.C (T (1:ℤ)) : (LaurentPolynomial K)[X])*Polynomial.C (T (-1:ℤ))=1 :=
      ((Polynomial.C : LaurentPolynomial K→+*(LaurentPolynomial K)[X]).map_mul _ _).symm.trans
        ((congrArg Polynomial.C hT).trans (map_one _))
    exact ((LaurentPolynomial.isUnit_T (R := K) 1).map Polynomial.C).mul_left_cancel (hmul.trans hmul'.symm)
  cases h with
  | ofNat n =>
    change r (↑(w^(n:ℤ)) : A)=Polynomial.C (T (n:ℤ))
    rw [zpow_natCast,Units.val_pow_eq_pow_val,map_pow,hw,← map_pow,LaurentPolynomial.T_pow,mul_one]
  | negSucc n =>
    have hh : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
    rw [hh,zpow_neg,zpow_natCast,← inv_pow,Units.val_pow_eq_pow_val,map_pow,hInv,← map_pow,LaurentPolynomial.T_pow,mul_neg_one]

def originalActualWNamedHorizontalScalar (h : ℤ) (i j : Fin 2) : Γ(W₀ K,H K i j) :=
  (H K i j).topIso.hom (↑(originalActualEulerSeamYUnit K i j ^ h) : Γ((H K i j).toScheme,⊤))
def originalActualWNamedVerticalScalar (q : ℕ) (i j : Fin 2) : Γ(W₀ K,V K i j) :=
  (V K i j).topIso.hom (↑(originalActualEulerSeamZUnit K i j ^ q) : Γ((V K i j).toScheme,⊤))

theorem original_actual_W_named_horizontal_signed_scalar_read (h : ℤ) (i j : Fin 2) :
    actualRefinementCoefficient (H K i j) (EH K i j).inv (originalActualWNamedHorizontalScalar K h i j)=
      Polynomial.C (T h) := by
  let U := H K i j
  let w := originalActualEulerSeamYUnit K i j
  let r := affineChartGlobalCoordinates (EH K i j)
  change r (U.topIso.inv (U.topIso.hom (↑(w^h) : Γ(U.toScheme,⊤))))=_
  rw [U.topIso.hom_inv_id_apply]
  exact horizontal_signed_power K r w (original_actual_Euler_seam_HChart_ratio K i j) h

theorem original_actual_W_named_vertical_scalar_read (q : ℕ) (i j : Fin 2) :
    actualRefinementCoefficient (V K i j) (EV K i j).inv (originalActualWNamedVerticalScalar K q i j)=
      LaurentPolynomial.T (q:ℤ) := by
  let U := V K i j
  let w := originalActualEulerSeamZUnit K i j
  let r := affineChartGlobalCoordinates (EV K i j)
  change r (U.topIso.inv (U.topIso.hom (↑(w^q) : Γ(U.toScheme,⊤))))=_
  rw [U.topIso.hom_inv_id_apply,Units.val_pow_eq_pow_val,map_pow,original_actual_Euler_seam_VChart_ratio K i j,
    LaurentPolynomial.T_pow,mul_one]

end EPIPaperISexticProj.E0AlgebraicSpecialization
