import BiranIIBinaryForm

/-! Hasse coefficients of a binary form at an arbitrary affine center. -/
namespace BiranII
open Module Polynomial
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

def linePower (a x : K) (n : ℕ) : K[X] := (X * C x + C a)^n

def digit (a : K) (n j : ℕ) : K := a^(n-j) * n.choose j

theorem linePower_coeff (a x : K) (n j : ℕ) :
    (linePower a x n).coeff j = digit a n j * x^j := by
  unfold linePower digit
  rw [add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C]
  rw [Finset.sum_eq_single j, coeff_X_pow_self]
  · ring
  · intro i _ hi
    simp [coeff_X_pow, hi.symm]
  · intro h
    have hl : n < j := by simpa using h
    rw [Nat.choose_eq_zero_of_lt hl]
    simp

def deltaJet (p : K × K) (m n j : ℕ) : Layer K j :=
  fun i => digit p.1 m i.val * digit p.2 n i.rev.val

theorem deltaJet_line (p w : K × K) (m n j : ℕ) :
    (linePower p.1 w.1 m * linePower p.2 w.2 n).coeff j =
      homValue (deltaJet p m n j) w := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : j-i.val = i.rev.val := by have := rev_total i; omega
  rw [linePower_coeff, linePower_coeff, hr]
  unfold deltaJet
  ring

def restrictLine (p w : K × K) (c : Layer K k) : K[X] :=
  ∑ i, C (c i) * (linePower p.1 w.1 i.val * linePower p.2 w.2 i.rev.val)

theorem restrictLine_eval (p w : K × K) (c : Layer K k) (t : K) :
    (restrictLine p w c).eval t = homValue c (p+t • w) := by
  simp only [restrictLine,eval_finsetSum,eval_mul,eval_C,linePower,eval_pow,eval_add,eval_X,
    homValue,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm p.1, add_comm p.2, mul_assoc]

def valueMap (K : Type*) [Field K] (k : ℕ) (w : K × K) : Layer K k →ₗ[K] K where
  toFun c := homValue c w
  map_add' u v := by simp [homValue, add_mul, Finset.sum_add_distrib]
  map_smul' r u := by simp [homValue, Finset.mul_sum, mul_assoc]

theorem hom_zero_iff [Infinite K] (c : Layer K k) : c = 0 ↔ ∀ w, homValue c w = 0 := by
  constructor
  · rintro rfl w
    exact (valueMap K k w).map_zero
  · intro h
    have e : polynomialChart K (k+1) c = 0 := by
      apply Polynomial.funext
      intro x
      rw [eval_zero, ← univ_chart]
      exact h _
    exact polynomialChart_injective (e.trans (map_zero _).symm)

def hasseLayer (p : K × K) (k j : ℕ) : Layer K k →ₗ[K] Layer K j where
  toFun c := ∑ i, c i • deltaJet p i.val i.rev.val j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [mul_smul, Finset.smul_sum]

theorem hasseLayer_line (p w : K × K) (c : Layer K k) (j : ℕ) :
    (restrictLine p w c).coeff j = homValue (hasseLayer p k j c) w := by
  change _ = valueMap K j w (∑ i, c i • deltaJet p i.val i.rev.val j)
  rw [restrictLine, finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, deltaJet_line, map_smul]
  rfl

end
end BiranII
