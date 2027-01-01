import EPIPaperISexticOriginalCobleDVRSecondActualEulerAllLaurentModelUnits
import Mathlib.Tactic.Ring

/-! Signed polynomial relation of the actual seam generators on
the precise horizontal and vertical Laurent overlaps. The positive
multipliers are inverse to the seam ideal's frame transition. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleSecondBlowupChart LaurentPolynomial
open scoped Polynomial
universe u
variable (K : Type u) [Field K]
/-- z−y², x²z−1, 1−y²w, x²−w on true cells
(1,0),(0,0),(1,1),(0,1), respectively. -/
def originalCobleDVRSecondActualEulerSeamPolynomial (i j : Fin 2) : (K[X])[X] :=
  if i=0 then
    if j=0 then (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)
    else -(Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))
  else
    if j=0 then Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)
    else -((Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1))

theorem originalCobleDVRSecondActualEulerSeamPolynomial_regular (i j : Fin 2) :
    IsRegular (originalCobleDVRSecondActualEulerSeamPolynomial K i j) := by
  have hc : (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2) : (K[X])[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hm : (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1 : (K[X])[X]) ≠ 0 := by
    intro h
    have h₀ := congrArg (fun p : (K[X])[X] => p.coeff 0) h
    have h₀' : (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1 : (K[X])[X]).coeff 0=0 :=
      h₀.trans (Polynomial.coeff_zero 0)
    have h₁ : -(1 : K[X])=0 := by
      simpa only [Polynomial.coeff_sub,Polynomial.coeff_mul_X_zero,AddMonoidAlgebra.coeff_one_zero,zero_sub] using h₀'
    exact one_ne_zero (neg_eq_zero.mp h₁)
  apply IsRegular.of_ne_zero
  fin_cases i <;> fin_cases j
  · exact hm
  · exact neg_ne_zero.mpr hc
  · exact hc
  · exact neg_ne_zero.mpr hm

private abbrev F := originalCobleDVRSecondActualEulerSeamPolynomial K
private abbrev H (b : Bool) := standardBinaryProductHorizontalLaurentMap K b
private abbrev V (b : Bool) := standardBinaryProductVerticalLaurentMap K b
private abbrev y : (LaurentPolynomial K)[X] := Polynomial.C (LaurentPolynomial.T 1)
private abbrev yi : (LaurentPolynomial K)[X] := Polynomial.C (LaurentPolynomial.T (-1))
private abbrev z : LaurentPolynomial (K[X]) := LaurentPolynomial.T 1
private abbrev zi : LaurentPolynomial (K[X]) := LaurentPolynomial.T (-1)
private abbrev C₂ : LaurentPolynomial (K[X]) := LaurentPolynomial.C ((Polynomial.X : K[X])^2)

private theorem y_inv : y K * yi K=1 := by
  have h : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K)*LaurentPolynomial.T (-1)=1 :=
    (LaurentPolynomial.T_add 1 (-1)).symm.trans (by rw [show (1 : ℤ)+(-1)=0 by decide,LaurentPolynomial.T_zero])
  exact ((Polynomial.C : LaurentPolynomial K→+*(LaurentPolynomial K)[X]).map_mul _ _).symm.trans
    ((congrArg (Polynomial.C : LaurentPolynomial K→+*(LaurentPolynomial K)[X]) h).trans (map_one _))

private theorem z_inv : z K * zi K=1 :=
  (LaurentPolynomial.T_add 1 (-1)).symm.trans (by rw [show (1 : ℤ)+(-1)=0 by decide,LaurentPolynomial.T_zero])

private theorem H_C (b : Bool) :
    H K b (Polynomial.C ((Polynomial.X : K[X])^2))=
      (Polynomial.C (LaurentPolynomial.T (if b then -1 else 1)))^2 := by
  calc
    _ = Polynomial.C (standardBinaryProductLaurentRow K b ((Polynomial.X : K[X])^2)) :=
      Polynomial.map_C _
    _ = Polynomial.C ((standardBinaryProductLaurentRow K b Polynomial.X)^2) :=
      congrArg Polynomial.C (map_pow _ _ _)
    _ = _ := (congrArg (fun c : LaurentPolynomial K => Polynomial.C (c^2))
      (standardBinaryProductLaurentRow_X K b)).trans (map_pow _ _ _)

private theorem H_X (b : Bool) : H K b Polynomial.X=Polynomial.X := Polynomial.map_X _
private theorem V_C (b : Bool) : V K b (Polynomial.C ((Polynomial.X : K[X])^2))=C₂ K :=
  standardBinaryProductLaurentRow_C (K[X]) b _
private theorem V_X (b : Bool) :
    V K b Polynomial.X=LaurentPolynomial.T (if b then -1 else 1) :=
  standardBinaryProductLaurentRow_X (K[X]) b

theorem originalCobleDVRSecondActualEulerSeamPolynomial_horizontal (i j : Fin 2) :
    (y K)^2 * H K true (F K i.rev j)=H K false (F K i j) := by
  have h : (y K)^2*(yi K)^2=1 := (mul_pow (y K) (yi K) 2).symm.trans
    ((congrArg (·^2) (y_inv K)).trans (one_pow 2))
  have hf0 : H K false (Polynomial.C ((Polynomial.X : K[X])^2))=(y K)^2 := H_C K false
  have hf1 : H K true (Polynomial.C ((Polynomial.X : K[X])^2))=(yi K)^2 := H_C K true
  fin_cases i <;> fin_cases j
  · change (y K)^2 * H K true (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)) =
      H K false (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)
    rw [map_sub,map_sub,map_mul,map_one,H_X,H_X,hf0,hf1]
    calc
      _ = (y K)^2*Polynomial.X-(y K)^2*(yi K)^2 := by ring
      _ = _ := by rw [h]
  · change (y K)^2 * H K true (-(Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)) =
      H K false (-(Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)))
    rw [map_neg,map_neg,map_sub,map_sub,map_mul,map_one,H_X,H_X,hf0,hf1]
    calc
      _ = (y K)^2-((y K)^2*(yi K)^2)*Polynomial.X := by ring
      _ = _ := by rw [h]; ring
  · change (y K)^2 * H K true (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1) =
      H K false (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))
    rw [map_sub,map_sub,map_mul,map_one,H_X,H_X,hf0,hf1]
    calc
      _ = (y K)^2*(yi K)^2*Polynomial.X-(y K)^2 := by ring
      _ = _ := by rw [h,one_mul]
  · change (y K)^2 * H K true (-(Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))) =
      H K false (-(Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1))
    rw [map_neg,map_neg,map_sub,map_sub,map_mul,map_one,H_X,H_X,hf0,hf1]
    calc
      _ = (y K)^2*(yi K)^2-(y K)^2*Polynomial.X := by ring
      _ = _ := by rw [h]; ring

theorem originalCobleDVRSecondActualEulerSeamPolynomial_vertical (i j : Fin 2) :
    z K * V K true (F K i j.rev)=V K false (F K i j) := by
  have h := z_inv K
  have hf0 : V K false Polynomial.X=z K := V_X K false
  have hf1 : V K true Polynomial.X=zi K := V_X K true
  fin_cases i <;> fin_cases j
  · change z K * V K true (-(Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))) =
      V K false (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)
    rw [map_neg,map_sub,map_sub,map_mul,map_one,hf0,hf1,V_C,V_C]
    calc
      _ = C₂ K*z K-z K*zi K := by ring
      _ = _ := by rw [h]
  · change z K * V K true (Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1) =
      V K false (-(Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)))
    rw [map_neg,map_sub,map_sub,map_mul,map_one,hf0,hf1,V_C,V_C]
    calc
      _ = C₂ K*(z K*zi K)-z K := by ring
      _ = _ := by rw [h,mul_one]; ring
  · change z K * V K true (-(Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1)) =
      V K false (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))
    rw [map_neg,map_sub,map_sub,map_mul,map_one,hf0,hf1,V_C,V_C]
    calc
      _ = z K-C₂ K*(z K*zi K) := by ring
      _ = _ := by rw [h,mul_one]
  · change z K * V K true (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2)) =
      V K false (-(Polynomial.C ((Polynomial.X : K[X])^2)*Polynomial.X-1))
    rw [map_neg,map_sub,map_sub,map_mul,map_one,hf0,hf1,V_C,V_C]
    calc
      _ = z K*zi K-C₂ K*z K := by ring
      _ = _ := by rw [h]; ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
