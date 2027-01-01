import EPIPaperICriticalProjectiveGlobalSectionOverlap

/-! The actual pair and triple intersections of the original polynomial
projective plane are positive-degree basic opens. The fraction formulas
here belong to the original twisting sheaf, not an abstract Laurent ring. -/
namespace EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (R : Type u) [CommRing R]

structure RegularHomogeneousDenominator (d : ℕ) where
  val : MvPolynomial (Fin 3) R
  mem : val ∈ planeGrading R d
  positive : 0 < d
  regular : IsRegular val

def pairDenominator (i j : Fin 3) : RegularHomogeneousDenominator R 2 where
  val := X i * X j
  mem := SetLike.mul_mem_graded (baseCoord_degree R i) (baseCoord_degree R j)
  positive := two_pos
  regular := (MvPolynomial.isRegular_X (n := i) (R := R)).mul
    (MvPolynomial.isRegular_X (n := j) (R := R))

def tripleDenominator (i j k : Fin 3) : RegularHomogeneousDenominator R 3 where
  val := (X i * X j) * X k
  mem := SetLike.mul_mem_graded (pairDenominator R i j).mem (baseCoord_degree R k)
  positive := by decide
  regular := (pairDenominator R i j).regular.mul (MvPolynomial.isRegular_X (n := k) (R := R))

abbrev productOpen {d : ℕ} (v : RegularHomogeneousDenominator R d) :
    (Proj (planeGrading R)).Opens := Proj.basicOpen (planeGrading R) v.val

theorem original_pair_open (i j : Fin 3) :
    productOpen R (pairDenominator R i j) = baseOpen R i ⊓ baseOpen R j :=
  Proj.basicOpen_mul (planeGrading R) (X i) (X j)

theorem original_triple_open (i j k : Fin 3) :
    productOpen R (tripleDenominator R i j k) = (baseOpen R i ⊓ baseOpen R j) ⊓ baseOpen R k := by
  exact (Proj.basicOpen_mul (planeGrading R) ((X i : MvPolynomial (Fin 3) R) * X j) (X k)).trans
    (congrArg (fun U : (Proj (planeGrading R)).Opens => U ⊓ baseOpen R k)
      (original_pair_open R i j))

theorem denominator_pow_mem {d : ℕ} (v : RegularHomogeneousDenominator R d) (N : ℕ) :
    v.val ^ N ∈ planeGrading R (N * d) := by
  simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded N v.mem

theorem product_open_le_power {d : ℕ} (v : RegularHomogeneousDenominator R d) (N : ℕ) :
    productOpen R v ≤ Proj.basicOpen (planeGrading R) (v.val ^ N) :=
  fun x hx hpow => hx (x.isPrime.mem_of_pow_mem N hpow)

def productFraction {d : ℕ} (v : RegularHomogeneousDenominator R d) {D : ℤ} {N n : ℕ}
    (h : (n : ℤ) = (N * d : ℕ) + D) (F : planeGrading R n) :
    Γ(Proj.twistingSheaf (planeGrading R) D, productOpen R v) :=
  Proj.twistingSheaf.const h F.val (v.val ^ N) F.property (denominator_pow_mem R v N)
    (productOpen R v) (product_open_le_power R v N)

theorem actual_product_section_exists_fraction {d : ℕ} (v : RegularHomogeneousDenominator R d)
    {D : ℤ} (s : Γ(Proj.twistingSheaf (planeGrading R) D, productOpen R v)) :
    ∃ (N n : ℕ) (h : (n : ℤ) = (N * d : ℕ) + D) (F : planeGrading R n),
      s = productFraction R v h F := by
  obtain ⟨N, n, h, f, hf, he⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen v.mem v.positive s
  exact ⟨N, n, h, ⟨f, hf⟩, he⟩

theorem actual_restricted_product_fractions_eq_iff {d d₁ d₂ : ℕ}
    (v : RegularHomogeneousDenominator R d)
    (v₁ : RegularHomogeneousDenominator R d₁) (v₂ : RegularHomogeneousDenominator R d₂)
    (h₁ : productOpen R v ≤ productOpen R v₁) (h₂ : productOpen R v ≤ productOpen R v₂)
    {D : ℤ} {N₁ N₂ n₁ n₂ : ℕ}
    (e₁ : (n₁ : ℤ) = (N₁ * d₁ : ℕ) + D) (e₂ : (n₂ : ℤ) = (N₂ * d₂ : ℕ) + D)
    (F₁ : planeGrading R n₁) (F₂ : planeGrading R n₂) :
    (Proj.twistingSheaf (planeGrading R) D).presheaf.map (homOfLE h₁).op
      (productFraction R v₁ e₁ F₁) =
      (Proj.twistingSheaf (planeGrading R) D).presheaf.map (homOfLE h₂).op
        (productFraction R v₂ e₂ F₂) ↔
      v₂.val ^ N₂ * F₁.val = v₁.val ^ N₁ * F₂.val := by
  have hi := HomogeneousIdeal.mem_irrelevant_of_mem (planeGrading R) v.positive v.mem
  rw [productFraction, productFraction, Proj.twistingSheaf.res_const, Proj.twistingSheaf.res_const,
    Proj.twistingSheaf.const_eq_const_iff hi]
  constructor
  · rintro ⟨N, h⟩
    exact sub_eq_zero.mp (((v.regular.pow N).left.mul_left_eq_zero_iff).mp h)
  · intro h
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, h, sub_self]

end
end EPIPaperI.CriticalOriginalProjectiveProductFractionCharts
