import EPI.QuartetSystem

/-! The actual binary leading form. Degrees in these formulas are bounds, so the leading form may vanish. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

abbrev top (d : ℕ) := homogeneousComponent (σ := Fin 2) (R := K) d
abbrev forms (K : Type*) [Field K] (d : ℕ) := homogeneousSubmodule (Fin 2) K d

theorem top_mul (a : f.totalDegree ≤ m) (b : g.totalDegree ≤ n) :
    top (m+n) (f*g) = top m f * top n g := by
  have z := (homogeneousComponent_isHomogeneous m f).mul (homogeneousComponent_isHomogeneous n g)
  ext1 i
  by_cases hi : i.degree = m+n
  · rw [top,coeff_homogeneousComponent,ite_eq_left hi,coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have h : e.1.degree + e.2.degree = m+n := by
      rw [degree_eq,degree_eq,← hi,← Finset.mem_antidiagonal.mp he,degree_eq,Finsupp.add_apply,Finsupp.add_apply]
      omega
    rw [top,top,coeff_homogeneousComponent,coeff_homogeneousComponent]
    by_cases hx : m < e.1.degree
    · rw [coeff_eq_zero_of_totalDegree_lt (show f.totalDegree < e.1.degree from by omega)]
      simp
    by_cases hy : n < e.2.degree
    · rw [coeff_eq_zero_of_totalDegree_lt (show g.totalDegree < e.2.degree from by omega)]
      simp
    rw [ite_eq_left (show e.1.degree = m by omega),ite_eq_left (show e.2.degree = n by omega)]
  · rw [top,coeff_homogeneousComponent,ite_eq_right hi]
    symm
    have e := homogeneousComponent_eq_self z
    have t := congrArg (fun F : R K => F.coeff i) e
    rw [coeff_homogeneousComponent,ite_eq_right hi] at t
    exact t.symm

theorem top_pow (a : f.totalDegree ≤ m) (r : ℕ) : top (m*r) (f^r) = (top m f)^r := by
  induction r with
  | zero => simp [top]
  | succ r ih =>
    have hd : (f^r).totalDegree ≤ m*r :=
      (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ a).trans_eq (mul_comm _ _))
    rw [Nat.mul_succ,pow_succ,top_mul hd a,ih,pow_succ]

theorem vanish (a : f.totalDegree ≤ m) :
    top m f = 0 ↔ f = 0 ∨ f.totalDegree < m := by
  constructor
  · intro z
    cases m with
    | zero =>
      rw [top,homogeneousComponent_zero] at z
      exact Or.inl ((totalDegree_eq_zero_iff_eq_C.mp (by omega)).trans z)
    | succ m =>
      right
      rw [totalDegree, Finset.sup_lt_iff (Nat.succ_pos m)]
      intro i hi
      have h : i.degree ≤ m+1 := (Finset.le_sup (f := fun x : Fin 2 →₀ ℕ => x.degree) hi).trans a
      have e : i.degree ≠ m+1 := by
        intro eq
        have := congrArg (fun F : R K => F.coeff i) z
        rw [top,coeff_homogeneousComponent,ite_eq_left eq] at this
        exact (mem_support_iff.mp hi) this
      exact lt_of_le_of_ne h e
  · rintro (rfl|h)
    · exact map_zero _
    · exact homogeneousComponent_eq_zero _ _ h

end
end EPI.Leading
