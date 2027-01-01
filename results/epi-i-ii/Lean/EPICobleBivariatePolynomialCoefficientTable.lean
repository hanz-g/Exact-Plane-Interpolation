import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact reassembly of the same bivariate polynomial after reversing
which variable is the outer polynomial. This is a finite coefficient
table, not any new chart or rational function. -/
noncomputable section
namespace EPI.CobleBivariatePolynomialCoefficientTable
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u v
variable (K : Type u) [Field K] {S : Type v} [CommRing S]

def bivariateBaseCoefficient (P : (K[X])[X]) (q j : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (q+1), Polynomial.C ((P.coeff k).coeff j)*Polynomial.X^k

theorem bivariate_base_coefficient_degree_le (P : (K[X])[X]) (q j : ℕ) :
    (bivariateBaseCoefficient K P q j).natDegree ≤ q := by
  unfold bivariateBaseCoefficient
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ q := by have := Finset.mem_range.mp hk; omega
  exact Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add]
    exact hk')

theorem bivariate_eval₂_same_coefficient_table
    (P : (K[X])[X]) (h q : ℕ) (hP : P.natDegree ≤ q)
    (hCoe : ∀ k : ℕ, (P.coeff k).natDegree ≤ h)
    (f : K →+* S) (y z : S) :
    P.eval₂ (Polynomial.eval₂RingHom f y) z =
      ∑ j ∈ Finset.range (h+1), (bivariateBaseCoefficient K P q j).eval₂ f z*y^j := by
  let F := Polynomial.eval₂RingHom f y
  let G := Polynomial.eval₂RingHom F z
  have hF (c : K) : F (Polynomial.C c) = f c := Polynomial.eval₂_C _ _
  have hX : F Polynomial.X = y := Polynomial.eval₂_X _ _
  have hG (p : K[X]) : G (Polynomial.C p) = F p := Polynomial.eval₂_C _ _
  have hZ : G Polynomial.X = z := Polynomial.eval₂_X _ _
  have hF' (k : ℕ) : F (P.coeff k) =
      ∑ j ∈ Finset.range (h+1), f ((P.coeff k).coeff j)*y^j := by
    have h := congrArg F (Polynomial.as_sum_range_C_mul_X_pow' (P.coeff k) (by
      have := hCoe k
      omega : (P.coeff k).natDegree < h+1))
    simpa only [map_sum,map_mul,map_pow,hF,hX] using h
  have hG' : G P = ∑ k ∈ Finset.range (q+1), F (P.coeff k)*z^k := by
    have h := congrArg G (Polynomial.as_sum_range_C_mul_X_pow' P (by omega : P.natDegree < q+1))
    simpa only [map_sum,map_mul,map_pow,hG,hZ] using h
  change G P = _
  rw [hG']
  calc
    _ = ∑ k ∈ Finset.range (q+1), (∑ j ∈ Finset.range (h+1), f ((P.coeff k).coeff j)*y^j)*z^k := by
      simp only [hF']
    _ = ∑ j ∈ Finset.range (h+1), (∑ k ∈ Finset.range (q+1), f ((P.coeff k).coeff j)*z^k)*y^j := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      unfold bivariateBaseCoefficient
      rw [Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]

end EPI.CobleBivariatePolynomialCoefficientTable
