import BiranIISites
import BiranIIRegular
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul

/-! Explicit universal matrix of the original marked affine map `BiranII.atSites`.
The two finite indices inside a row or column are the author's degree layer
and its binary-monomial coordinate; no alternative jet map is defined. -/
namespace EPIShared.ActualAtSitesMatrix

open BiranII MvPolynomial
open scoped BigOperators
noncomputable section

abbrev Column (d : ℕ) := Σ j : Fin d, Fin (j.val + 1)
abbrev Row {ι : Type*} (n : ι → ℕ) := Σ i : ι, Column (n i)

def universalMatrix (K : Type*) [CommRing K] {ι : Type*} (n : ι → ℕ) (d : ℕ) :
    Matrix (Row n) (Column d) (MvPolynomial (ι × Bool) K) :=
  Matrix.of fun ρ u =>
    (X (ρ.1, true) ^ (u.2.val - ρ.2.2.val) * C (u.2.val.choose ρ.2.2.val : K)) *
      (X (ρ.1, false) ^ (u.2.rev.val - ρ.2.2.rev.val) *
        C (u.2.rev.val.choose ρ.2.2.rev.val : K))

theorem universalMatrix_eval_entry {K ι : Type*} [Field K]
    (n : ι → ℕ) (p : ι → K × K) (d : ℕ) (ρ : Row n) (u : Column d) :
    ((universalMatrix K n d).map (MvPolynomial.eval (components p))) ρ u =
      deltaJet (p ρ.1) u.2.val u.2.rev.val ρ.2.1.val ρ.2.2 := by
  have hx : MvPolynomial.eval (components p) (X (ρ.1, true)) = (p ρ.1).1 :=
    (MvPolynomial.eval_X (f := components p) (ρ.1, true)).trans rfl
  have hy : MvPolynomial.eval (components p) (X (ρ.1, false)) = (p ρ.1).2 :=
    (MvPolynomial.eval_X (f := components p) (ρ.1, false)).trans rfl
  change MvPolynomial.eval (components p)
    ((X (ρ.1, true) ^ (u.2.val - ρ.2.2.val) * C (u.2.val.choose ρ.2.2.val : K)) *
      (X (ρ.1, false) ^ (u.2.rev.val - ρ.2.2.rev.val) *
        C (u.2.rev.val.choose ρ.2.2.rev.val : K))) = _
  simp only [map_mul, map_pow, hx, hy, MvPolynomial.eval_C, deltaJet, digit]

/-- After the explicitly shown currying of the original input/output coordinates,
the specialized matrix is the original actual jet linear map on every input. -/
theorem universalMatrix_mulVec_atSites {K ι : Type*} [Field K]
    (n : ι → ℕ) (p : ι → K × K) (d : ℕ) (c : Lower K d) :
    Matrix.mulVec ((universalMatrix K n d).map (MvPolynomial.eval (components p)))
        (fun u : Column d => c u.1 u.2) =
      (fun ρ : Row n => atSites n p d c ρ.1 ρ.2.1 ρ.2.2) := by
  funext ρ
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sigma]
  simp only [universalMatrix_eval_entry, site_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (∑ s : Fin (l.val + 1),
      deltaJet (p ρ.1) s.val s.rev.val ρ.2.1.val ρ.2.2 * c l s) =
    ((∑ s : Fin (l.val + 1),
      c l s • deltaJet (p ρ.1) s.val s.rev.val ρ.2.1.val) : Layer K ρ.2.1.val) ρ.2.2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end
end EPIShared.ActualAtSitesMatrix
