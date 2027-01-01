import BiranIINativeEtaleMarkedTaylorScalarExtension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The genuine truncated polynomial quotient, not a numerical
certificate, is exactly the space of all literal jet coefficients
indexed by the pre-existing ordered degree/exponent columns.
This gives its exact triangular length including cutoff zero. -/
namespace BiranII.NativeTruncatedTaylorExactColumn
open MvPolynomial BiranII.UniversalEtaleTaylorRing
open BiranII.NativeEtaleMarkedTaylorScalarExtension EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u

def nativeTruncatedTaylorColumnExponent {n : ℕ} (b : Column n) : Fin 2 →₀ ℕ :=
  index b.2.val b.2.rev.val

theorem native_truncated_Taylor_column_exponent_degree {n : ℕ} (b : Column n) :
    (nativeTruncatedTaylorColumnExponent b).degree = b.1.val := by
  rw [nativeTruncatedTaylorColumnExponent,index_degree,Fin.val_rev]
  have hj := b.2.isLt
  omega

theorem native_truncated_Taylor_column_exponent_lt {n : ℕ} (b : Column n) :
    (nativeTruncatedTaylorColumnExponent b).degree < n := by
  rw [native_truncated_Taylor_column_exponent_degree]
  exact b.1.isLt

theorem native_truncated_Taylor_column_exponent_injective (n : ℕ) :
    Function.Injective (@nativeTruncatedTaylorColumnExponent n) := by
  rintro ⟨t,j⟩ ⟨t',j'⟩ h
  have hd := congrArg (fun m : Fin 2 →₀ ℕ => m.degree) h
  rw [native_truncated_Taylor_column_exponent_degree,native_truncated_Taylor_column_exponent_degree] at hd
  have ht : t = t' := Fin.ext hd
  subst t'
  have hj : j = j' := by
    apply Fin.ext
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa only [nativeTruncatedTaylorColumnExponent,index_fst] using h0
  subst j'
  rfl

theorem native_truncated_Taylor_column_exponent_exists
    (n : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree < n) :
    ∃ b : Column n, nativeTruncatedTaylorColumnExponent b = m := by
  let t : Fin n := ⟨m.degree,hm⟩
  let j : Fin (t.val+1) := ⟨m 0,by dsimp [t]; rw [EPI.PolynomialJet.degree_eq]; omega⟩
  have hRev : j.rev.val = m 1 := by
    rw [Fin.val_rev]
    dsimp [j,t]
    rw [EPI.PolynomialJet.degree_eq]
    omega
  refine ⟨⟨t,j⟩,?_⟩
  change index (m 0) j.rev.val = m
  rw [hRev,index_eta]

def nativeTruncatedTaylorColumnMap (k : Type u) [Field k] (n : ℕ) :
    Truncated k n →ₗ[k] (Column n → k) :=
  LinearMap.pi (fun b => truncatedCoeff k n (nativeTruncatedTaylorColumnExponent b)
    (native_truncated_Taylor_column_exponent_lt b))

theorem native_truncated_Taylor_columnMap_bijective (k : Type u) [Field k] (n : ℕ) :
    Function.Bijective (nativeTruncatedTaylorColumnMap k n) := by
  classical
  let f := nativeTruncatedTaylorColumnMap k n
  constructor
  · intro z z' hz
    apply sub_eq_zero.mp
    apply (truncatedTaylor_coefficients_detect_zero k n (z-z')).mp
    intro m hm
    obtain ⟨b,hb⟩ := native_truncated_Taylor_column_exponent_exists n m hm
    have h0 : f (z-z') = 0 := by rw [map_sub,hz,sub_self]
    have h := congrFun h0 b
    change truncatedCoeff k n (nativeTruncatedTaylorColumnExponent b)
      (native_truncated_Taylor_column_exponent_lt b) (z-z') = 0 at h
    subst m
    exact h
  · intro c
    let P : MvPolynomial (Fin 2) k :=
      ∑ b : Column n, monomial (nativeTruncatedTaylorColumnExponent b) (c b)
    refine ⟨Ideal.Quotient.mk _ P,?_⟩
    funext a
    change truncatedCoeff k n (nativeTruncatedTaylorColumnExponent a)
      (native_truncated_Taylor_column_exponent_lt a) (Ideal.Quotient.mk _ P) = c a
    rw [truncatedCoeff_mk]
    dsimp only [P]
    rw [MvPolynomial.coeff_sum,Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have he : nativeTruncatedTaylorColumnExponent b ≠ nativeTruncatedTaylorColumnExponent a :=
        fun h => hba (native_truncated_Taylor_column_exponent_injective n h)
      simp [MvPolynomial.coeff_monomial,he]
    · simp

def nativeTruncatedTaylorColumnEquiv (k : Type u) [Field k] (n : ℕ) :
    Truncated k n ≃ₗ[k] (Column n → k) :=
  LinearEquiv.ofBijective (nativeTruncatedTaylorColumnMap k n)
    (native_truncated_Taylor_columnMap_bijective k n)

theorem native_truncated_Taylor_columnEquiv_apply (k : Type u) [Field k] (n : ℕ)
    (z : Truncated k n) (b : Column n) :
    nativeTruncatedTaylorColumnEquiv k n z b =
      truncatedCoeff k n (nativeTruncatedTaylorColumnExponent b)
        (native_truncated_Taylor_column_exponent_lt b) z := rfl

theorem native_truncated_Taylor_exact_length (k : Type u) [Field k] (n : ℕ) :
    FiniteDimensional k (Truncated k n) ∧ Module.finrank k (Truncated k n) = BiranII.tri n := by
  let e := nativeTruncatedTaylorColumnEquiv k n
  refine ⟨Module.Finite.equiv e.symm,?_⟩
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card,EPIShared.ActualAtSitesMatrix.card_column]
end
end BiranII.NativeTruncatedTaylorExactColumn
