import EPICobleWeightedTriangularEigenCoefficient
import EPICobleFractionalOrderTransfer

/-! Converse to fractional triangular extraction. A polynomial
with exactly the given completed homogeneous expansion satisfies
the integral weight filtration as soon as all fractional eigen
coefficients meet their exact orders. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialCoefficientIdeal
open Polynomial EPI.CobleFractionalOrderTransfer EPIPaperI.CobleWeightedCartierLift
open scoped BigOperators
set_option autoImplicit false
universe u v
variable {R : Type u} [CommRing R] {L : Type v} [Field L]

theorem fractional_eigen_orders_force_integral_weighted_polynomial
    (i : R →+* L) (hi : Function.Injective i) (x u₀ : R) (hu : IsUnit u₀)
    (h t : ℕ) (P : R[X]) (b : Fin (h+1) → L)
    (hP : P.map i = triangularEigenExpansion h (i u₀) b)
    (hB : ∀ j : Fin (h+1), FractionalAtLeast i x (t-2*j.val) (b j)) :
    P ∈ weightIdeal (Polynomial.C x) Polynomial.X t := by
  classical
  choose r hr using hB
  let c (j : Fin (h+1)) : R := x^(t-2*j.val)*r j
  have hc (j : Fin (h+1)) : i (c j) = b j := by
    change i (x^(t-2*j.val)*r j) = _
    rw [map_mul,map_pow,← hr j]
  have hMap : (triangularEigenExpansion h u₀ c).map i =
      triangularEigenExpansion h (i u₀) b := by
    unfold triangularEigenExpansion
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_X,hc]
  have hEq : P = triangularEigenExpansion h u₀ c :=
    Polynomial.map_injective i hi (hP.trans hMap.symm)
  rw [hEq]
  apply (weighted_triangular_eigen_coefficients x u₀ hu h t c).mpr
  intro j
  exact ⟨r j,rfl⟩

end EPI.CobleWeightedPolynomialCoefficientIdeal
