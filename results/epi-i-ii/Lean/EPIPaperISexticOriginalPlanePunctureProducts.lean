import EPIPaperISexticOriginalPlaneNegativeTwist

/-! Two test products on the same original plane for the negative-twist
puncture argument. This isolates the degree obstruction before the
actual marked-point and old blow-up descent. The coefficient arrays are
left explicit so the next leaf can use the original residue readbacks. -/
noncomputable section

namespace EPIPaperISexticProj
open MvPolynomial
universe u v
variable (K : Type u) [Field K]

def originalPlanePunctureFactor (j : Fin 3) (b : K) : SexticPlanePoly K :=
  planeY K j - C b * planeY K 0

def originalPlanePunctureProduct {ι : Type v} [Fintype ι] (j : Fin 3) (b : ι → K) :
    SexticPlanePoly K :=
  ∏ i, originalPlanePunctureFactor K j (b i)

private theorem factor_as_add (j : Fin 3) (b : K) :
    originalPlanePunctureFactor K j b = planeY K j + C (-b) * planeY K 0 := by
  unfold originalPlanePunctureFactor
  rw [map_neg, neg_mul, sub_eq_add_neg]

private theorem offTerm_degree_le (j : Fin 3) (hj : j ≠ 0) (b : K) :
    (C (-b) * planeY K 0).degreeOf j ≤ 0 := by
  have h := degreeOf_C_mul_le (planeY K 0) j (-b)
  have hz : (planeY K 0).degreeOf j = 0 := degreeOf_X_of_ne hj
  exact h.trans hz.le

private theorem mul_factor_degree (j : Fin 3) (hj : j ≠ 0) (b : K)
    {p : SexticPlanePoly K} (hp : p ≠ 0) :
    (p * originalPlanePunctureFactor K j b).degreeOf j = p.degreeOf j + 1 := by
  have h₁ : (p * planeY K j).degreeOf j = p.degreeOf j + 1 := by
    change (p * MvPolynomial.X j).degreeOf j = p.degreeOf j + 1
    simpa only [pow_one] using degreeOf_mul_X_self_pow_eq_add_of_ne_zero j 1 hp
  have h₂ : (p * (C (-b) * planeY K 0)).degreeOf j ≤ p.degreeOf j :=
    (degreeOf_mul_le j p _).trans (by
      have h := offTerm_degree_le K j hj b
      omega)
  have hlt : (p * (C (-b) * planeY K 0)).degreeOf j < (p * planeY K j).degreeOf j := by
    omega
  calc
    _ = (p * planeY K j + p * (C (-b) * planeY K 0)).degreeOf j := by
      rw [factor_as_add, mul_add]
    _ = (p * planeY K j).degreeOf j := degreeOf_add_eq_of_degreeOf_lt hlt
    _ = _ := h₁

private theorem factor_nonzero (j : Fin 3) (hj : j ≠ 0) (b : K) :
    originalPlanePunctureFactor K j b ≠ 0 := by
  have h := mul_factor_degree K j hj b (p := 1) one_ne_zero
  intro hz
  rw [hz, mul_zero, degreeOf_zero, degreeOf_one] at h
  omega

theorem originalPlanePunctureProduct_nonzero {ι : Type v} [Fintype ι]
    (j : Fin 3) (hj : j ≠ 0) (b : ι → K) :
    originalPlanePunctureProduct K j b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact factor_nonzero K j hj (b i)

theorem originalPlanePunctureProduct_homogeneous {ι : Type v} [Fintype ι]
    (j : Fin 3) (b : ι → K) :
    originalPlanePunctureProduct K j b ∈ planeGrade K (Fintype.card ι) := by
  unfold originalPlanePunctureProduct
  change MvPolynomial.IsHomogeneous (∏ i, originalPlanePunctureFactor K j (b i)) (Fintype.card ι)
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_univ] using
    IsHomogeneous.prod (Finset.univ : Finset ι) (fun i => originalPlanePunctureFactor K j (b i))
      (fun _ => (1 : ℕ)) (fun i _ =>
        (isHomogeneous_X K j).sub (isHomogeneous_C_mul_X (b i) (0 : Fin 3)))

private theorem mul_testProduct_degree {ι : Type v} [Fintype ι]
    (j : Fin 3) (hj : j ≠ 0) (b : ι → K) {p : SexticPlanePoly K} (hp : p ≠ 0) :
    (p * originalPlanePunctureProduct K j b).degreeOf j =
      p.degreeOf j + Fintype.card ι := by
  classical
  have h (s : Finset ι) (f : SexticPlanePoly K) (hf : f ≠ 0) :
      (f * ∏ i ∈ s, originalPlanePunctureFactor K j (b i)).degreeOf j =
        f.degreeOf j + s.card := by
    induction s using Finset.cons_induction generalizing f with
    | empty => simp only [Finset.prod_empty, mul_one, Finset.card_empty, add_zero]
    | cons i s hi ih =>
      rw [Finset.prod_cons, ← mul_assoc, Finset.card_cons]
      have hne : f * originalPlanePunctureFactor K j (b i) ≠ 0 :=
        mul_ne_zero hf (factor_nonzero K j hj (b i))
      rw [ih _ hne, mul_factor_degree K j hj (b i) hf]
      omega
  simpa only [originalPlanePunctureProduct, Finset.card_univ] using h Finset.univ p hp

private theorem testProduct_left_off_degree {ι : Type v} [Fintype ι] (b : ι → K) :
    (originalPlanePunctureProduct K 1 b).degreeOf (2 : Fin 3) = 0 := by
  unfold originalPlanePunctureProduct
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_prod_le (2 : Fin 3) Finset.univ _).trans ?_
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  rw [factor_as_add]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le (2 : Fin 3) _ _).trans ?_
  have hz : (planeY K 1).degreeOf (2 : Fin 3) = 0 :=
    degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 1)
  exact max_le hz.le (offTerm_degree_le K 2 (by decide) (b i))

private theorem mul_testProduct_pow_degree {ι : Type v} [Fintype ι]
    (j : Fin 3) (hj : j ≠ 0) (b : ι → K) (n : ℕ) {p : SexticPlanePoly K} (hp : p ≠ 0) :
    (p * (originalPlanePunctureProduct K j b)^n).degreeOf j =
      p.degreeOf j + n * Fintype.card ι := by
  induction n generalizing p with
  | zero => simp only [pow_zero, mul_one, zero_mul, add_zero]
  | succ n ih =>
    rw [pow_succ', ← mul_assoc]
    have hne : p * originalPlanePunctureProduct K j b ≠ 0 :=
      mul_ne_zero hp (originalPlanePunctureProduct_nonzero K j hj b)
    rw [ih hne, mul_testProduct_degree K j hj b hp, Nat.succ_mul]
    omega

/-- For two products of the original coordinate factors, a cross-product
between negative-twist numerators has zero left numerator. No comaximality
of two line equations in a multivariate ring is presumed. -/
theorem originalPlanePuncture_cross_zero {ι : Type v} [Fintype ι]
    (a b : ι → K) (k l : ℕ) (p q : SexticPlanePoly K)
    (hq : q.totalDegree < l * Fintype.card ι)
    (he : (originalPlanePunctureProduct K 2 b)^l * p =
      (originalPlanePunctureProduct K 1 a)^k * q) : p = 0 := by
  by_contra hp
  have hright :
      (q * (originalPlanePunctureProduct K 1 a)^k).degreeOf (2 : Fin 3) ≤ q.totalDegree := by
    have hz : ((originalPlanePunctureProduct K 1 a)^k).degreeOf (2 : Fin 3) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (degreeOf_pow_le (2 : Fin 3) (originalPlanePunctureProduct K 1 a) k).trans
        (by rw [testProduct_left_off_degree, mul_zero])
    exact (degreeOf_mul_le (2 : Fin 3) q _).trans (by
      rw [hz, add_zero]
      exact degreeOf_le_totalDegree q 2)
  have hc : p * (originalPlanePunctureProduct K 2 b)^l =
      q * (originalPlanePunctureProduct K 1 a)^k :=
    (mul_comm _ _).trans (he.trans (mul_comm _ _))
  have h := congrArg (fun f : SexticPlanePoly K => f.degreeOf (2 : Fin 3)) hc
  rw [mul_testProduct_pow_degree K 2 (by decide) b l hp] at h
  omega

/-- Literal vanishing after evaluation at any one of the specified marks,
using that same mark's own coordinate in the test product. -/
theorem originalPlanePunctureProduct_read_zero {ι : Type v} [Fintype ι]
    (j : Fin 3) (a : ι → K) (i : ι) (e : SexticPlanePoly K →+* K)
    (hc : ∀ r : K, e (C r) = r) (h₀ : e (planeY K 0) = 1)
    (hj : e (planeY K j) = a i) :
    e (originalPlanePunctureProduct K j a) = 0 := by
  classical
  rw [originalPlanePunctureProduct, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [originalPlanePunctureFactor, map_sub, map_mul, hc, h₀, mul_one, hj, sub_self]

end EPIPaperISexticProj
