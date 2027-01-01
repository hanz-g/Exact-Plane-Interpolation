import EPIPaperICobleWBranchGraphRows
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Lean.Elab.Tactic.Omega

/-! Convert the literal original local branch orders (13.4) to the
global factor of each graph row, for the same distinct set of branch
parameters. This concerns a prescribed polynomial and does not
assert the geometric order conditions for extending sections. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K]

theorem translateYToSeries_eq_polynomial_taylor (a : K) (f : K[X]) :
    translateYToSeries K a f = (Polynomial.taylor a f : PowerSeries K) := by
  have h : translateYToSeries K a =
      (Polynomial.coeToPowerSeries.ringHom (R := K)).comp (Polynomial.taylorAlgHom a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change (Polynomial.C c).eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X) =
        (Polynomial.taylor a (Polynomial.C c) : PowerSeries K)
      rw [Polynomial.eval₂_C,Polynomial.taylor_C,Polynomial.coe_C]
    · change Polynomial.X.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X) =
        (Polynomial.taylor a Polynomial.X : PowerSeries K)
      rw [Polynomial.eval₂_X,Polynomial.taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,add_comm]
  exact RingHom.congr_fun h f

theorem shifted_linear_factor_pow_dvd_of_series_coeff (a : K) (f : K[X]) (e : ℕ)
    (hf : ∀ m : ℕ, m < e → PowerSeries.coeff m (translateYToSeries K a f) = 0) :
    (Polynomial.X - Polynomial.C a)^e ∣ f := by
  have h : Polynomial.X^e ∣ Polynomial.taylor a f := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro m hm
    have h₀ := hf m hm
    rwa [translateYToSeries_eq_polynomial_taylor,Polynomial.coeff_coe] at h₀
  obtain ⟨g,hg⟩ := h
  refine ⟨Polynomial.taylor (-a) g,?_⟩
  have ht := congrArg (Polynomial.taylor (-a)) hg
  simpa only [Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero,Polynomial.taylor_mul,
    Polynomial.taylor_X_pow,map_neg,sub_eq_add_neg] using ht

theorem branchGraphRows_dvd_at_actual_branch (a : K) (p t : ℕ) (rows : Fin (p+1) → K[X])
    (h : (PowerSeries.X : BranchSeries K)^t ∣
      branchSeriesMap K a (originalGraphExpandedPolynomial K p rows))
    (j : Fin (p+1)) :
    (Polynomial.X - Polynomial.C a)^(t-2*j.val) ∣ rows j := by
  apply shifted_linear_factor_pow_dvd_of_series_coeff K a (rows j) (t-2*j.val)
  intro m hm
  exact branchSeriesGraphRows_vanish_below_of_weight K a p t rows h j m (by omega)

theorem branchGraphRows_divisible_by_marked_product
    {ι : Type w} [Fintype ι] (a : ι → K) (ha : Function.Injective a)
    (p t : ℕ) (rows : Fin (p+1) → K[X])
    (h : ∀ i : ι, (PowerSeries.X : BranchSeries K)^t ∣
      branchSeriesMap K (a i) (originalGraphExpandedPolynomial K p rows))
    (j : Fin (p+1)) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (a i)))^(t-2*j.val) ∣ rows j := by
  classical
  let F (i : ι) : K[X] := Polynomial.X - Polynomial.C (a i)
  let e := t-2*j.val
  have hcop : Pairwise (fun i k : ι => IsCoprime ((F i)^e) ((F k)^e)) := by
    intro i k hik
    have hne : a i - a k ≠ 0 := sub_ne_zero.mpr (fun he => hik (ha he))
    have H : IsCoprime (F i) (F k) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hne)
    exact H.pow
  have hprod : (∏ i : ι, (F i)^e) ∣ rows j :=
    Fintype.prod_dvd_of_coprime hcop (fun i =>
      branchGraphRows_dvd_at_actual_branch K (a i) p t rows (h i) j)
  change (∏ i : ι, F i)^e ∣ rows j
  exact (Finset.prod_pow Finset.univ e F) ▸ hprod

end EPIPaperI.CobleWBranchSeries
