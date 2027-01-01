import EPIOriginalNormalizationFinitePoleApproximation

/-! Choose the pure principal part of any rational function at a finite
parameter. The degree constraint is exact when the pole term is nonzero;
the zero-multiplicity case explicitly contributes zero. -/
noncomputable section
open scoped Polynomial

namespace EPIOriginalPrincipalParts
universe u
variable {K : Type u} [Field K]

theorem ratFunc_oneFinitePole (a : K) (r : RatFunc K) :
    let i := algebraMap K[X] (RatFunc K)
    ∃ (n : ℕ) (h p q : K[X]), q.eval a ≠ 0 ∧ (h = 0 ∨ h.natDegree < n) ∧
      r = i h / i ((Polynomial.X - Polynomial.C a)^n) + i p / i q := by
  let i := algebraMap K[X] (RatFunc K)
  let d := RatFunc.denom r
  let n := d.rootMultiplicity a
  let D : K[X] := (Polynomial.X - Polynomial.C a)^n
  obtain ⟨q, hd, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd d (RatFunc.denom_ne_zero r) a
  have hq : q.eval a ≠ 0 := fun he =>
    hndvd (Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot a from he))
  have hd' : i d = i D * i q :=
    (congrArg i hd).trans (map_mul i D q)
  have hr : r = i (RatFunc.num r) / (i D * i q) :=
    (RatFunc.num_div_denom r).symm.trans (congrArg (fun w => i (RatFunc.num r) / w) hd')
  by_cases hn : n = 0
  · refine ⟨n, 0, RatFunc.num r, q, hq, Or.inl rfl, ?_⟩
    exact hr.trans (by
      simp only [D, hn, pow_zero, map_one, one_mul, map_zero, zero_div, zero_add]
      rfl)
  · obtain ⟨h, p, hh, hp⟩ :=
      finitePole_rational_decompose a (RatFunc.num r) q n (Nat.pos_of_ne_zero hn) hq
    exact ⟨n, h, p, q, hq, Or.inr hh, hr.trans hp⟩

theorem oneFinitePole_denominator_at_other (a b : K) (n : ℕ) (h : b ≠ a) :
    ((Polynomial.X - Polynomial.C a)^n).eval b ≠ 0 := by
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact pow_ne_zero n (sub_ne_zero.mpr h)

end EPIOriginalPrincipalParts
