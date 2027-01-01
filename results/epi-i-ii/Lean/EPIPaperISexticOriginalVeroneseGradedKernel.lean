import EPIPaperISexticOriginalPrincipalKernel

/-! The actual degree-six substitution, restricted to a homogeneous source
piece, has the true principal kernel in that same degree. This is the
graded rank-nullity input, not a Hilbert polynomial / delta theorem. -/
noncomputable section
namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private def literalSexticSubstitutionAlg : SexticPlanePoly K →ₐ[K] Poly K :=
  MvPolynomial.aeval (forms K)

theorem literalSexticSubstitutionAlg_actual (p : SexticPlanePoly K) :
    literalSexticSubstitutionAlg K p = literalSexticSubstitution K p := rfl

def literalSexticSubstitutionOnGrade (n : ℕ) :
    ↥(planeGrade K n) →ₗ[K] ↥(grade K (6*n)) where
  toFun p := ⟨literalSexticSubstitution K p.1, literalSexticSubstitution_homogeneous K n p.1 p.2⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (literalSexticSubstitution K) p.1 q.1
  map_smul' c p := by
    apply Subtype.ext
    exact (literalSexticSubstitutionAlg K).toLinearMap.map_smul c p.1

theorem literalSexticSubstitutionOnGrade_value (n : ℕ) (p : ↥(planeGrade K n)) :
    ((literalSexticSubstitutionOnGrade K n p : ↥(grade K (6*n))) : Poly K) =
      literalSexticSubstitution K p.1 := rfl

def literalSexticImplicitEquationMulOnGrade (n : ℕ) :
    ↥(planeGrade K n) →ₗ[K] ↥(planeGrade K (n+6)) where
  toFun p := ⟨p.1 * literalSexticImplicitEquation K,
    (show MvPolynomial.IsHomogeneous p.1 n from p.2).mul
      (literalSexticImplicitEquation_homogeneous K)⟩
  map_add' p q := by
    apply Subtype.ext
    exact add_mul p.1 q.1 (literalSexticImplicitEquation K)
  map_smul' c p := by
    apply Subtype.ext
    exact smul_mul_assoc c p.1 (literalSexticImplicitEquation K)

theorem literalSexticImplicitEquationMulOnGrade_injective (n : ℕ) :
    Function.Injective (literalSexticImplicitEquationMulOnGrade K n) := by
  intro p q h
  have h₀ : p.1 * literalSexticImplicitEquation K = q.1 * literalSexticImplicitEquation K :=
    congrArg Subtype.val h
  exact Subtype.ext (mul_right_cancel₀ (literalSexticImplicitEquation_ne_zero K) h₀)

private theorem literalSexticGradeComponent_mul (n : ℕ) (p : SexticPlanePoly K) :
    MvPolynomial.homogeneousComponent (n+6) (p * literalSexticImplicitEquation K) =
      MvPolynomial.homogeneousComponent n p * literalSexticImplicitEquation K := by
  have h : MvPolynomial.IsWeightedHomogeneous (1 : Fin 3 → ℕ)
      (literalSexticImplicitEquation K) 6 := literalSexticImplicitEquation_homogeneous K
  have hl : (6 : ℕ) ≤ n+6 := Nat.le_add_left 6 n
  have hw := MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
    (f := p) h hl
  change MvPolynomial.homogeneousComponent (n+6) (p * literalSexticImplicitEquation K) =
    MvPolynomial.homogeneousComponent (n+6-6) p * literalSexticImplicitEquation K at hw
  simpa only [Nat.add_sub_cancel] using hw

theorem literalSexticSubstitutionOnGrade_ker_eq_mul_range [CharZero K] (n : ℕ) :
    (literalSexticSubstitutionOnGrade K (n+6)).ker =
      (literalSexticImplicitEquationMulOnGrade K n).range := by
  ext z
  constructor
  · intro hz
    have hval : literalSexticSubstitution K z.1 = 0 := by
      have hh := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
      exact hh
    have hzI : z.1 ∈ literalSexticProjectiveIdeal K := RingHom.mem_ker.mpr hval
    rw [literalSexticOriginalProjectiveIdeal_eq_span_implicitEquation K] at hzI
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hzI
    have hzH : MvPolynomial.IsHomogeneous z.1 (n+6) := z.2
    have hz' : MvPolynomial.homogeneousComponent n p * literalSexticImplicitEquation K = z.1 := by
      calc
        _ = MvPolynomial.homogeneousComponent (n+6) (p * literalSexticImplicitEquation K) :=
          (literalSexticGradeComponent_mul K n p).symm
        _ = MvPolynomial.homogeneousComponent (n+6) z.1 :=
          congrArg (MvPolynomial.homogeneousComponent (n+6))
            ((mul_comm p (literalSexticImplicitEquation K)).trans hp.symm)
        _ = z.1 := MvPolynomial.homogeneousComponent_eq_self hzH
    exact ⟨⟨MvPolynomial.homogeneousComponent n p, MvPolynomial.homogeneousComponent_mem n p⟩,
      Subtype.ext hz'⟩
  · rintro ⟨p, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change literalSexticSubstitution K (p.1 * literalSexticImplicitEquation K) = 0
    rw [map_mul, literalSexticImplicitEquation_substitution K, mul_zero]

end EPIPaperISexticProj
