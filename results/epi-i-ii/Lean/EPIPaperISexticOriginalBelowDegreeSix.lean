import EPIPaperISexticOriginalVeroneseGradedKernel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The projective original sextic has no homogeneous relation in
lower degree. This applies to the exact pullback of the frame cubic
and to the degree-below-six actual seam restriction. -/
noncomputable section
namespace EPIPaperISexticProj

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalSexticSubstitution_eq_zero_of_degree_lt_six
    (f : SexticPlanePoly K) (hf : f.totalDegree < 6)
    (h : literalSexticSubstitution K f = 0) : f = 0 := by
  by_contra hn
  have hm : f ∈ literalSexticProjectiveIdeal K := RingHom.mem_ker.mpr h
  rw [literalSexticOriginalProjectiveIdeal_eq_span_implicitEquation] at hm
  obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp hm
  have hg₀ : g ≠ 0 := by
    intro hz
    apply hn
    rw [hg,hz,mul_zero]
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain
    (literalSexticImplicitEquation_ne_zero K) hg₀
  rw [← hg, literalSexticImplicitEquation_totalDegree] at hdeg
  omega

theorem originalSexticSubstitutionOnGrade_injective_lt_six (n : ℕ) (hn : n < 6) :
    Function.Injective (literalSexticSubstitutionOnGrade K n) := by
  intro p q h
  apply Subtype.ext
  have hpq : literalSexticSubstitution K (p.1 - q.1) = 0 := by
    have hp := congrArg Subtype.val h
    change literalSexticSubstitution K p.1 = literalSexticSubstitution K q.1 at hp
    rw [map_sub,hp,sub_self]
  have hd : MvPolynomial.IsHomogeneous (p.1 - q.1) n :=
    (show MvPolynomial.IsHomogeneous p.1 n from p.2).sub q.2
  exact sub_eq_zero.mp (originalSexticSubstitution_eq_zero_of_degree_lt_six K _
    (hd.totalDegree_le.trans_lt hn) hpq)

end EPIPaperISexticProj
