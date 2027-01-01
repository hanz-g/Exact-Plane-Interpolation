import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! An explicit principal-part representative at a finite point of the
binary rational source. The pole term has a strictly smaller numerator
degree, so contributes no pole at infinity. -/
noncomputable section
open scoped Polynomial

namespace EPIOriginalPrincipalParts
universe u
variable {K : Type u} [Field K]

private theorem linear_coprime_of_evaluation_ne_zero (a : K) (q : K[X])
    (hq : q.eval a ≠ 0) : IsCoprime (Polynomial.X - Polynomial.C a) q := by
  let D : K[X] := Polynomial.X - Polynomial.C a
  obtain ⟨d, hd⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := a)
  have hd' : q - D * d = Polynomial.C (q.eval a) := by
    calc
      _ = q - (q - Polynomial.C (q.eval a)) := congrArg (fun y => q - y) hd.symm
      _ = _ := sub_sub_cancel _ _
  let c := Polynomial.C ((q.eval a)⁻¹)
  refine ⟨-(c * d), c, ?_⟩
  change -(c * d) * D + c * q = 1
  calc
    _ = c * (q - D * d) := by ring
    _ = c * Polynomial.C (q.eval a) := congrArg (fun y => c * y) hd'
    _ = 1 := by
      change Polynomial.C ((q.eval a)⁻¹) * Polynomial.C (q.eval a) = 1
      rw [← map_mul, inv_mul_cancel₀ hq, map_one]

theorem finitePole_polynomial_remainder (a : K) (p q : K[X]) (n : ℕ) (hn : 0 < n)
    (hq : q.eval a ≠ 0) :
    ∃ h r : K[X], h.natDegree < n ∧ p = q * h + (Polynomial.X - Polynomial.C a)^n * r := by
  let D : K[X] := (Polynomial.X - Polynomial.C a)^n
  have hc : IsCoprime D q := (linear_coprime_of_evaluation_ne_zero a q hq).pow_left
  obtain ⟨c, d, hd⟩ := hc
  let h := (d * p) %ₘ D
  let r := c * p + q * ((d * p) /ₘ D)
  have hD : D.Monic := (Polynomial.monic_X_sub_C a).pow n
  have hdeg : D.natDegree = n := by
    exact (Polynomial.natDegree_pow (Polynomial.X - Polynomial.C a) n).trans
      ((congrArg (n * ·) (Polynomial.natDegree_X_sub_C a)).trans (mul_one n))
  have hD1 : D ≠ 1 := by
    intro he
    have hzero : n = 0 := hdeg.symm.trans ((congrArg (fun f : K[X] => f.natDegree) he).trans Polynomial.natDegree_one)
    exact (Nat.ne_of_gt hn) hzero
  have hh : h.natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt (d * p) hD hD1).trans_eq hdeg
  have hdiv : h + D * ((d * p) /ₘ D) = d * p := Polynomial.modByMonic_add_div (d * p) D
  refine ⟨h, r, hh, ?_⟩
  change p = q * h + D * r
  calc
    p = (c * D + d * q) * p := by rw [hd, one_mul]
    _ = q * (d * p) + D * (c * p) := by ring
    _ = q * (h + D * ((d * p) /ₘ D)) + D * (c * p) :=
      congrArg (fun y => q * y + D * (c * p)) hdiv.symm
    _ = q * h + D * r := by dsimp [r]; ring

theorem finitePole_rational_decompose (a : K) (p q : K[X]) (n : ℕ) (hn : 0 < n)
    (hq : q.eval a ≠ 0) :
    let D : K[X] := (Polynomial.X - Polynomial.C a)^n
    let i := algebraMap K[X] (RatFunc K)
    ∃ h r : K[X], h.natDegree < n ∧
      i p / (i D * i q) = i h / i D + i r / i q := by
  let D : K[X] := (Polynomial.X - Polynomial.C a)^n
  let i := algebraMap K[X] (RatFunc K)
  change ∃ h r : K[X], h.natDegree < n ∧ i p / (i D * i q) = i h / i D + i r / i q
  obtain ⟨h, r, hh, hpr⟩ := finitePole_polynomial_remainder a p q n hn hq
  have hi : Function.Injective i := IsFractionRing.injective K[X] (RatFunc K)
  have hD₀ : D ≠ 0 := pow_ne_zero n (Polynomial.X_sub_C_ne_zero a)
  have hD : i D ≠ 0 := fun hz => hD₀ (hi (hz.trans i.map_zero.symm))
  have hq₀ : q ≠ 0 := by
    intro h0
    exact hq (by rw [h0, Polynomial.eval_zero])
  have hq' : i q ≠ 0 := fun hz => hq₀ (hi (hz.trans i.map_zero.symm))
  have hh' : i p = i q * i h + i D * i r := by
    change p = q * h + D * r at hpr
    exact (congrArg i hpr).trans (by simp only [map_add, map_mul])
  refine ⟨h, r, hh, ?_⟩
  calc
    i p / (i D * i q) = (i q * i h + i D * i r) / (i D * i q) :=
      congrArg (fun y : RatFunc K => y / (i D * i q)) hh'
    _ = i h / i D + i r / i q := by
      have h₁ : i q * i h / (i D * i q) = i h / i D :=
        (congrArg (fun x => x / (i D * i q)) (mul_comm (i q) (i h))).trans
          (mul_div_mul_right _ _ hq')
      have h₂ : i D * i r / (i D * i q) = i r / i q := by
        rw [mul_comm (i D) (i r), mul_comm (i D) (i q)]
        exact mul_div_mul_right _ _ hD
      rw [add_div, h₁, h₂]

end EPIOriginalPrincipalParts
