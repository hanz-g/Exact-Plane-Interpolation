import EPICobleWeightedTriangularEigenCoefficient
import EPICobleFractionalOrderTransfer

/-! Weighted exponents in the completed integral e-coordinate force
the coefficients of a fractional homogeneous eigen-expansion to be
integral with the exact same thresholds. No integrality assumption
on the chosen eigen coefficients is needed. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialCoefficientIdeal
open Polynomial EPI.CobleFractionalOrderTransfer EPIPaperI.CobleWeightedCartierLift
open scoped BigOperators
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R] {L : Type v} [Field L]

private def fractionalOrderAddSubgroup (i : R →+* L) (x : R) (n : ℕ) : AddSubgroup L where
  carrier := {b | FractionalAtLeast i x n b}
  zero_mem' := ⟨0,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro a b ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,by rw [hr,hs,map_add,mul_add]⟩
  neg_mem' := by
    rintro b ⟨r,hr⟩
    exact ⟨-r,by rw [hr,map_neg,mul_neg]⟩

private theorem fractional_order_weaken (i : R →+* L) (x : R) {n m : ℕ} (h : n ≤ m)
    {b : L} (hb : FractionalAtLeast i x m b) : FractionalAtLeast i x n b := by
  obtain ⟨r,hr⟩ := hb
  refine ⟨x^(m-n)*r,?_⟩
  have hAdd : n+(m-n) = m := by omega
  rw [hr,map_mul,map_pow,← mul_assoc,← pow_add,hAdd]

private theorem fractional_order_mul_image (i : R →+* L) (x : R) (n : ℕ)
    {b : L} (hb : FractionalAtLeast i x n b) (r : R) :
    FractionalAtLeast i x n (b*i r) := by
  obtain ⟨c,hc⟩ := hb
  exact ⟨c*r,by rw [hc,map_mul,mul_assoc]⟩

theorem integral_weighted_polynomial_forces_fractional_eigen_orders
    (i : R →+* L) (x u₀ : R) (hu : IsUnit u₀) (h t : ℕ)
    (P : R[X]) (b : Fin (h+1) → L)
    (hW : P ∈ weightIdeal (Polynomial.C x) Polynomial.X t)
    (hP : P.map i = triangularEigenExpansion h (i u₀) b) :
    ∀ j : Fin (h+1), FractionalAtLeast i x (t-2*j.val) (b j) := by
  let T (k : Fin (h+1)) := Polynomial.C (b k) *
    (Polynomial.X^k.val * (Polynomial.X + Polynomial.C (i u₀))^(h-k.val))
  have hQ := (weighted_polynomial_coefficients_iff x t P).mp hW
  have hAll (j : ℕ) : ∀ hj : j < h+1, FractionalAtLeast i x (t-2*j) (b ⟨j,hj⟩) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      let J : Fin (h+1) := ⟨j,hj⟩
      let n := t-2*j
      let A := fractionalOrderAddSubgroup i x n
      have hsum : (∑ k : Fin (h+1), (T k).coeff j) = i (P.coeff j) := by
        have he := congrArg (fun Q : L[X] => Q.coeff j) hP
        rw [Polynomial.coeff_map,triangularEigenExpansion,Polynomial.finsetSum_coeff] at he
        exact he.symm
      have hp : (∑ k : Fin (h+1), (T k).coeff j) ∈ A := by
        obtain ⟨r,hr⟩ := hQ j
        change FractionalAtLeast i x n _
        exact ⟨r,by rw [hsum,hr,map_mul,map_pow]⟩
      have hErase : (∑ k ∈ Finset.univ.erase J, (T k).coeff j) ∈ A := by
        apply A.sum_mem
        intro k hk
        have hne : k.val ≠ j := fun he => (Finset.mem_erase.mp hk).1 (Fin.ext he)
        by_cases hkj : k.val < j
        · have hb : FractionalAtLeast i x n (b k) :=
            fractional_order_weaken i x (by dsimp only [n]; omega) (ih k.val hkj k.isLt)
          let U : R[X] := Polynomial.X^k.val * (Polynomial.X + Polynomial.C u₀)^(h-k.val)
          have hC : (Polynomial.X^k.val * (Polynomial.X+Polynomial.C (i u₀))^(h-k.val)).coeff j =
              i (U.coeff j) := by
            rw [← Polynomial.coeff_map]
            unfold U
            simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
          change FractionalAtLeast i x n ((T k).coeff j)
          dsimp only [T]
          rw [Polynomial.coeff_C_mul,hC]
          exact fractional_order_mul_image i x n hb _
        · have hjk : j < k.val := by omega
          rw [show (T k).coeff j = 0 from triangular_eigen_summand_above_zero h (i u₀) b J k hjk]
          exact A.zero_mem
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ J)] at hp
      have hD : (T J).coeff j ∈ A := by
        simpa only [add_sub_cancel_left] using A.sub_mem hp hErase
      rw [show (T J).coeff j = b J*(i u₀)^(h-j) from triangular_eigen_summand_diagonal h (i u₀) b J] at hD
      have hd : FractionalAtLeast i x n (b J*(i u₀)^(h-j)) := hD
      obtain ⟨r,hr⟩ := (hu.pow (h-j)).exists_right_inv
      have hMul := fractional_order_mul_image i x n hd r
      have hr' : (i u₀)^(h-j)*i r = 1 := by rw [← map_pow,← map_mul,hr,map_one]
      rwa [mul_assoc,hr',mul_one] at hMul
  intro j
  exact hAll j.val j.isLt

end EPI.CobleWeightedPolynomialCoefficientIdeal
