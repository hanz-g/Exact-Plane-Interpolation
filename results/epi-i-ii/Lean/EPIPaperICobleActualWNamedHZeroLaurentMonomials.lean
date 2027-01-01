import EPIPaperICobleStandardBinaryProductLaurentMaps
import EPIProductTwistCoefficientBox

/-! The actual four-cell Laurent maps send reflected bounded
monomials to exactly the same section with the named twist power.
This is the algebra for reversing the original cell read. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open LaurentPolynomial
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
abbrev actualWNamedMonomial (a b : ℕ) : (K[X])[X] :=
  Polynomial.C ((Polynomial.X : K[X])^a)*Polynomial.X^b
private abbrev H (b : Bool) := standardBinaryProductHorizontalLaurentMap K b
private abbrev V (b : Bool) := standardBinaryProductVerticalLaurentMap K b
private abbrev y (e : ℤ) : (LaurentPolynomial K)[X] := Polynomial.C (T e)
private abbrev z (e : ℤ) : LaurentPolynomial (K[X]) := T e

private theorem h_read (r : Bool) (a b : ℕ) :
    H K r (actualWNamedMonomial K a b)=Polynomial.C (T (if r then -1 else 1)^a)*Polynomial.X^b := by
  let g := H K r
  have hC : g (Polynomial.C ((Polynomial.X : K[X])^a))=
      Polynomial.C (T (if r then -1 else 1)^a) := by
    calc
      _ = Polynomial.C (standardBinaryProductLaurentRow K r ((Polynomial.X : K[X])^a)) :=
        Polynomial.map_C _
      _ = Polynomial.C ((standardBinaryProductLaurentRow K r Polynomial.X)^a) :=
        congrArg Polynomial.C (map_pow _ _ _)
      _ = _ := congrArg (fun t : LaurentPolynomial K => Polynomial.C (t^a))
        (standardBinaryProductLaurentRow_X K r)
  have hX : g Polynomial.X=Polynomial.X := Polynomial.map_X _
  change g (Polynomial.C ((Polynomial.X : K[X])^a)*Polynomial.X^b)=_
  exact (map_mul g _ _).trans (congrArg₂ (·*·) hC
    ((map_pow g _ _).trans (congrArg (fun t : (LaurentPolynomial K)[X] => t^b) hX)))
private theorem v_read (r : Bool) (a b : ℕ) :
    V K r (actualWNamedMonomial K a b)=LaurentPolynomial.C ((Polynomial.X : K[X])^a)*(T (if r then -1 else 1))^b := by
  let g := V K r
  have hC : g (Polynomial.C ((Polynomial.X : K[X])^a))=LaurentPolynomial.C ((Polynomial.X : K[X])^a) :=
    standardBinaryProductLaurentRow_C (K[X]) r _
  have hX : g Polynomial.X=T (if r then -1 else 1) := standardBinaryProductLaurentRow_X (K[X]) r
  change g (Polynomial.C ((Polynomial.X : K[X])^a)*Polynomial.X^b)=_
  exact (map_mul g _ _).trans (congrArg₂ (·*·) hC
    ((map_pow g _ _).trans (congrArg (fun t : LaurentPolynomial (K[X]) => t^b) hX)))

theorem actual_W_named_horizontal_monomial_match (h a b : ℕ) (ha : a≤h) :
    H K false (actualWNamedMonomial K a b)=
      H K true (actualWNamedMonomial K (h-a) b)*y K (h:ℤ) := by
  rw [h_read,h_read]
  change Polynomial.C (T (1:ℤ)^a)*Polynomial.X^b =
    (Polynomial.C (T (-1:ℤ)^(h-a))*Polynomial.X^b)*Polynomial.C (T (h:ℤ))
  rw [LaurentPolynomial.T_pow,LaurentPolynomial.T_pow,mul_one,mul_neg_one]
  have he : (-((h-a:ℕ):ℤ))+(h:ℤ)=(a:ℤ) := by omega
  have ht : (T (-((h-a:ℕ):ℤ)) : LaurentPolynomial K)*T (h:ℤ)=T (a:ℤ) :=
    (LaurentPolynomial.T_add _ _).symm.trans (congrArg T he)
  calc
    _ = Polynomial.C (T (-((h-a:ℕ):ℤ))*T (h:ℤ))*Polynomial.X^b := by rw [ht]
    _ = _ := by
      rw [map_mul]
      ac_rfl

theorem actual_W_named_vertical_monomial_match (q a b : ℕ) (hb : b≤q) :
    V K false (actualWNamedMonomial K a b)=
      V K true (actualWNamedMonomial K a (q-b))*z K (q:ℤ) := by
  rw [v_read,v_read]
  change LaurentPolynomial.C ((Polynomial.X : K[X])^a)*T (1:ℤ)^b =
    LaurentPolynomial.C ((Polynomial.X : K[X])^a)*T (-1:ℤ)^(q-b)*T (q:ℤ)
  rw [LaurentPolynomial.T_pow,LaurentPolynomial.T_pow,mul_one,mul_neg_one]
  have he : (-((q-b:ℕ):ℤ))+(q:ℤ)=(b:ℤ) := by omega
  have ht : (T (-((q-b:ℕ):ℤ)) : LaurentPolynomial (K[X]))*T (q:ℤ)=T (b:ℤ) :=
    (LaurentPolynomial.T_add _ _).symm.trans (congrArg T he)
  rw [mul_assoc,ht]

theorem actual_W_named_monomial_double_coefficient (a b i j : ℕ) :
    ((actualWNamedMonomial K a b).coeff j).coeff i =
      if i=a ∧ j=b then 1 else 0 := by
  change ((Polynomial.C ((Polynomial.X : K[X])^a)*Polynomial.X^b).coeff j).coeff i=_
  rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.X_pow_eq_monomial]
  by_cases hj : j=b
  · subst j
    rw [Polynomial.coeff_monomial,Finsupp.single_eq_same,Polynomial.coeff_monomial]
    by_cases hi : i=a
    · subst i
      simp
    · rw [Finsupp.single_eq_of_ne hi]
      simp [hi]
  · rw [Polynomial.coeff_monomial,Finsupp.single_eq_of_ne hj,Polynomial.coeff_zero]
    simp [hj]

end EPIPaperI.CobleSecondBlowupChart
