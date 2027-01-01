import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Arbitrary commutative-base coefficient truncation for the genuine
augmentation-ideal powers of the two-variable polynomial ring. -/
namespace BiranII.OriginalTauPolynomialTruncation

open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u

abbrev TruncMonomial (m : ℕ) := {e : Fin 2 →₀ ℕ // Finsupp.degree e < m}

theorem trunc_monomial_finite (m : ℕ) : Finite (TruncMonomial m) := by
  let f (x : TruncMonomial m) (i : Fin 2) : Fin m := ⟨x.1 i, (Finsupp.le_degree i x.1).trans_lt x.2⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

variable (S : Type u) [CommRing S] (m : ℕ)

local notation "P" => MvPolynomial (Fin 2) S
local notation "J" => (idealOfVars (Fin 2) S)^m
local notation "Q" => P ⧸ J

def truncatePolynomialCoefficients : P →ₗ[S] (TruncMonomial m →₀ S) where
  toFun p := Finsupp.subtypeDomain (fun e => Finsupp.degree e < m) p.coeff
  map_add' p q := by
    ext e
    change (p + q).coeff e.1 = p.coeff e.1 + q.coeff e.1
    exact congrArg (fun v : (Fin 2 →₀ ℕ) →₀ S => v e.1) (AddMonoidAlgebra.coeff_add p q)
  map_smul' a p := by
    ext e
    change (a • p).coeff e.1 = a • p.coeff e.1
    exact congrArg (fun v : (Fin 2 →₀ ℕ) →₀ S => v e.1) (AddMonoidAlgebra.coeff_smul a p)

theorem truncate_polynomial_coefficients_read (p : P) (e : TruncMonomial m) :
    truncatePolynomialCoefficients S m p e = p.coeff e.1 := rfl

theorem truncate_polynomial_coefficients_surjective :
    Function.Surjective (truncatePolynomialCoefficients S m) := by
  intro f
  let j : TruncMonomial m ↪ (Fin 2 →₀ ℕ) := Function.Embedding.subtype _
  let q : P := AddMonoidAlgebra.ofCoeff (Finsupp.embDomain j f)
  refine ⟨q, ?_⟩
  ext e
  change Finsupp.embDomain j f (j e) = f e
  exact Finsupp.embDomain_apply_self j f e

theorem truncate_polynomial_coefficients_kernel :
    LinearMap.ker (truncatePolynomialCoefficients S m) = (J).restrictScalars S := by
  ext p
  change (truncatePolynomialCoefficients S m p = 0) ↔ p ∈ J
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro hp e he
    have hz := DFunLike.congr_fun hp (⟨e, he⟩ : TruncMonomial m)
    change p.coeff e = 0 at hz
    exact hz
  · intro hp
    ext e
    change p.coeff e.1 = 0
    exact hp e.1 e.2

private abbrev classMap : P →ₗ[S] Q := (Ideal.Quotient.mkₐ S J).toLinearMap

private theorem class_kernel :
    LinearMap.ker (classMap S m) = LinearMap.ker (truncatePolynomialCoefficients S m) := by
  rw [truncate_polynomial_coefficients_kernel]
  ext p
  change Ideal.Quotient.mk J p = 0 ↔ p ∈ J
  exact Ideal.Quotient.eq_zero_iff_mem

def polynomialTruncationLinearEquiv : Q ≃ₗ[S] (TruncMonomial m →₀ S) :=
  ((classMap S m).quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective S J)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (class_kernel S m)).trans
      ((truncatePolynomialCoefficients S m).quotKerEquivOfSurjective
        (truncate_polynomial_coefficients_surjective S m)))

theorem polynomial_truncation_linear_equiv_mk (p : P) (e : TruncMonomial m) :
    polynomialTruncationLinearEquiv S m (Ideal.Quotient.mk J p) e = p.coeff e.1 := by
  let f := (classMap S m).quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective S J)
  have h : f.symm (Ideal.Quotient.mk J p) = Submodule.Quotient.mk p :=
    f.symm_apply_eq.mpr rfl
  rw [polynomialTruncationLinearEquiv, LinearEquiv.trans_apply]
  rw [h]
  rfl

theorem polynomial_truncation_nonzero_scalar_injective [IsDomain S] (a : S) (ha : a ≠ 0) :
    Function.Injective (fun x : Q => (algebraMap S Q a) * x) := by
  let E := polynomialTruncationLinearEquiv S m
  intro x y hxy
  apply E.injective
  have hs : a • x = a • y :=
    (Algebra.smul_def a x).trans (hxy.trans (Algebra.smul_def a y).symm)
  have h : a • (E x) = a • (E y) := by
    simpa only [map_smul] using congrArg E hs
  ext e
  have he := DFunLike.congr_fun h e
  change a * E x e = a * E y e at he
  exact mul_left_cancel₀ ha he

end
end BiranII.OriginalTauPolynomialTruncation
