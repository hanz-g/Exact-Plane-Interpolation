import BiranIINativeOriginalDirectionGlobalWeightedSection
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots

/-! The original infinitely-near point moves along its fixed exceptional
line in the actual chosen Rees pivot. Keep the linear combination of the
native global weighted coefficients, not an independently reselected
Taylor model. Differentiate the genuine coefficient rows of this
polynomial family; the lowered order and the negative directional
leading term are the local geometric part of Paper II (11.3). -/
namespace BiranII.NativeOriginalMovingDirectionTaylorDerivative
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalDirectionGlobalWeightedSection
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k]

/-- Radial coefficient of the strict chart equation, a polynomial in the
actual slope coordinate. Both pivot charts use radial variable 0, slope
variable 1 in the fixed native chart isomorphism. -/
def radialSlice (q : R k) (a : ℕ) : Polynomial k :=
  MvPolynomial.uniqueAlgEquiv k (Fin 1) ((MvPolynomial.finSuccEquiv k 1 q).coeff a)

theorem radialSlice_coeff (q : R k) (a b : ℕ) :
    (radialSlice q a).coeff b = q.coeff (EPI.PolynomialJet.index a b) := by
  rw [radialSlice,MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.finSuccEquiv_coeff_coeff]
  congr 1
  ext j
  fin_cases j
  · simp
  · have hL : (Finsupp.cons a (Finsupp.single (default : Fin 1) b)) (Fin.succ (0 : Fin 1)) = b := by
      rw [Finsupp.cons_succ]
      rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _,Finsupp.single_eq_same]
    exact hL.trans (EPI.PolynomialJet.index_snd a b).symm

theorem radialSlice_add (q r : R k) (a : ℕ) :
    radialSlice (q+r) a = radialSlice q a + radialSlice r a := by
  ext b
  rw [radialSlice_coeff,Polynomial.coeff_add,radialSlice_coeff,radialSlice_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]

private theorem radialSlice_monomial (x y a : ℕ) (c : k) :
    radialSlice (MvPolynomial.monomial (EPI.PolynomialJet.index x y) c) a =
      if x = a then Polynomial.monomial y c else 0 := by
  classical
  ext b
  rw [radialSlice_coeff]
  by_cases h : x = a
  · subst a
    rw [ite_eq_left rfl,Polynomial.coeff_monomial_apply]
    simp
  · have hne : EPI.PolynomialJet.index x y ≠ EPI.PolynomialJet.index a b :=
      fun e => h (EPI.PolynomialJet.index_eq.mp e).1
    rw [MvPolynomial.coeff_monomial,ite_eq_right hne,ite_eq_right h,Polynomial.coeff_zero]

/-- The actual slope-parameter polynomial for the (a,b) Taylor row. -/
def slopeHasseRow (q : R k) (a b : ℕ) : Polynomial k :=
  Polynomial.hasseDeriv b (radialSlice q a)

theorem slopeHasseRow_add (q r : R k) (a b : ℕ) :
    slopeHasseRow (q+r) a b = slopeHasseRow q a b + slopeHasseRow r a b := by
  simp only [slopeHasseRow,radialSlice_add,map_add]

/-- Reading this family at any actual slope t gives the exact translated
strict chart coefficient, not merely a model with the same dimension. -/
theorem actual_slopeHasseRow_eval (q : R k) (t : k) (a b : ℕ) :
    (slopeHasseRow q a b).eval t =
      (EPI.PolynomialJet.shift (0,t) q).coeff (EPI.PolynomialJet.index a b) := by
  induction q using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [← EPI.PolynomialJet.index_eta d,slopeHasseRow,radialSlice_monomial,
      EPI.PolynomialJet.index_monomial,EPI.PolynomialJet.translated_coeff]
    by_cases h : d 0 = a
    · rw [ite_eq_left h,Polynomial.hasseDeriv_monomial,Polynomial.eval_monomial,h]
      simp only [BiranII.digit,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one]
      ring
    · rw [ite_eq_right h,map_zero,Polynomial.eval_zero]
      have hz : BiranII.digit (0 : k) (d 0) a = 0 := by
        by_cases hlt : d 0 < a
        · rw [BiranII.digit,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]
        · rw [BiranII.digit,zero_pow (by omega : d 0 - a ≠ 0),zero_mul]
      rw [hz,zero_mul,mul_zero]
  | add q r hq hr =>
    rw [slopeHasseRow_add,Polynomial.eval_add,hq,hr,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]

/-- Differentiate the slope parameter, not the fixed radial coordinate. -/
theorem actual_slopeHasseRow_derivative (q : R k) (a b : ℕ) :
    Polynomial.derivative (slopeHasseRow q a b) = (b+1) • slopeHasseRow q a (b+1) := by
  have e := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R := k) 1 b) (radialSlice q a)
  simpa only [slopeHasseRow,LinearMap.comp_apply,Polynomial.hasseDeriv_one,
    Nat.add_comm 1 b,Nat.choose_one_right,LinearMap.smul_apply] using e

variable {J : Type w} [Fintype J]

/-- Finite polynomial family of original native global weighted sections:
the fixed pivot-frame coefficient at a slope t is their actual sum. -/
def nativeMovingDirectionFamilyCoefficient
    (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) (c : J → Polynomial k) (t : k) :
    NativeChart p i :=
  ∑ j, nativeCoeff p i (MvPolynomial.C ((c j).eval t)) *
    originalDirectionWeightedCoefficient p i ℓ (f j) (hOrder j)

/-- Coefficient row for the same actual native family, as a polynomial
in the one moving slope; f and all other marks stay fixed. -/
def nativeMovingDirectionFamilyRow
    (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (c : J → Polynomial k) (a b : ℕ) : Polynomial k :=
  ∑ j, c j * slopeHasseRow (strict p i ℓ (f j)) a b

theorem actual_native_moving_direction_family_polynomial
    (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) (c : J → Polynomial k) (t : k) :
    (EPI.Incidence.Coble.PlaneBlowup.polynomialChart (K := k) p i).symm
        (nativeMovingDirectionFamilyCoefficient p i ℓ f hOrder c t) =
      ∑ j, MvPolynomial.C ((c j).eval t) * strict p i ℓ (f j) := by
  classical
  rw [nativeMovingDirectionFamilyCoefficient,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,original_map,blow_C]
  have hStrict := (local_equation i (hOrder j)
    (originalDirectionWeightedCoefficient p i ℓ (f j) (hOrder j))).mp
      (actual_original_direction_weighted_coefficient_radial k p i ℓ (f j) (hOrder j))
  rw [hStrict]

/-- The polynomial family vanishes in the TRUE native thick quotient at
the same direction mark exactly when every indicated polynomial row
vanishes at that slope. -/
theorem actual_native_moving_direction_family_jet_iff
    (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) (c : J → Polynomial k) (t : k) :
    directionJetZero p i t n (nativeMovingDirectionFamilyCoefficient p i ℓ f hOrder c t) ↔
      ∀ a b : ℕ, a+b<n → (nativeMovingDirectionFamilyRow p i ℓ f c a b).eval t = 0 := by
  rw [actual_original_direction_jet_zero_iff k p i t n,
    actual_native_moving_direction_family_polynomial p i ℓ f hOrder c t,
    EPI.PolynomialJet.marked_iff]
  have e (a b : ℕ) :
      (nativeMovingDirectionFamilyRow p i ℓ f c a b).eval t =
        (EPI.PolynomialJet.shift (0,t)
          (∑ j, MvPolynomial.C ((c j).eval t) * strict p i ℓ (f j))).coeff
            (EPI.PolynomialJet.index a b) := by
    simp only [nativeMovingDirectionFamilyRow,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      actual_slopeHasseRow_eval,map_sum,map_mul,EPI.PolynomialJet.shift_C,
      MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul]
  constructor
  · intro h a b hab
    rw [e]
    exact h a b hab
  · intro h a b hab
    rw [← e]
    exact h a b hab

theorem actual_native_moving_direction_family_row_derivative
    (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (c : J → Polynomial k) (a b : ℕ) :
    Polynomial.derivative (nativeMovingDirectionFamilyRow p i ℓ f c a b) =
      nativeMovingDirectionFamilyRow p i ℓ f (fun j => Polynomial.derivative (c j)) a b +
      (b+1) • nativeMovingDirectionFamilyRow p i ℓ f c a (b+1) := by
  unfold nativeMovingDirectionFamilyRow
  rw [Polynomial.derivative_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.derivative_mul,actual_slopeHasseRow_derivative]
  simp only [nsmul_eq_mul]
  ring

/-- Original moving-mark derivative step in (11.3) on polynomial families
of actual native sections: order n+1 at every moving slope gives order n
for the differentiated coefficient family, with the exact negative
directional leading coefficient. No claimed generic rank bound yet. -/
theorem actual_native_moving_direction_family_lowering
    [Infinite k] (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) (c : J → Polynomial k)
    (h : ∀ t : k, directionJetZero p i t (n+1)
      (nativeMovingDirectionFamilyCoefficient p i ℓ f hOrder c t)) :
    (∀ t : k, directionJetZero p i t n
      (nativeMovingDirectionFamilyCoefficient p i ℓ f hOrder
        (fun j => Polynomial.derivative (c j)) t)) ∧
    (∀ a b : ℕ, a+b=n →
      nativeMovingDirectionFamilyRow p i ℓ f (fun j => Polynomial.derivative (c j)) a b =
        -((b+1) • nativeMovingDirectionFamilyRow p i ℓ f c a (b+1))) := by
  have hz (a b : ℕ) (hab : a+b<n+1) :
      nativeMovingDirectionFamilyRow p i ℓ f c a b = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    exact (actual_native_moving_direction_family_jet_iff p i ℓ (n+1) f hOrder c t).mp (h t) a b hab
  constructor
  · intro t
    apply (actual_native_moving_direction_family_jet_iff p i ℓ n f hOrder
      (fun j => Polynomial.derivative (c j)) t).mpr
    intro a b hab
    have e := actual_native_moving_direction_family_row_derivative p i ℓ f c a b
    rw [hz a b (by omega),map_zero,hz a (b+1) (by omega),nsmul_zero,add_zero] at e
    rw [← e,Polynomial.eval_zero]
  · intro a b hab
    have e := actual_native_moving_direction_family_row_derivative p i ℓ f c a b
    rw [hz a b (by omega),map_zero] at e
    exact eq_neg_iff_add_eq_zero.mpr e.symm

end
end BiranII.NativeOriginalMovingDirectionTaylorDerivative
