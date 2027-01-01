import EPIPaperISexticOriginalY0SubstitutionKernel
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Data.DFinsupp.BigOperators

/-! The prime homogeneous kernel of the actual sextic substitution,
with the original positive-degree element Y₀ still nonzero in the quotient. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev SexticPlanePoly := MvPolynomial (Fin 3) K

def literalSexticProjectiveIdeal : Ideal (SexticPlanePoly K) :=
  RingHom.ker (literalSexticSubstitution K)

instance literalSexticProjectiveIdeal_prime : (literalSexticProjectiveIdeal K).IsPrime :=
  RingHom.ker_isPrime (literalSexticSubstitution K)

private def sourceComp (n : ℕ) : SexticPlanePoly K →+ SexticPlanePoly K :=
  ((Submodule.subtype (planeGrade K n)).toAddMonoidHom).comp
    ((DFinsupp.evalAddMonoidHom (β := fun i : ℕ => planeGrade K i) n).comp
      (DirectSum.decomposeAddEquiv (planeGrade K)).toAddMonoidHom)

private def targetComp (n : ℕ) : Poly K →+ Poly K :=
  ((Submodule.subtype (grade K n)).toAddMonoidHom).comp
    ((DFinsupp.evalAddMonoidHom (β := fun i : ℕ => grade K i) n).comp
      (DirectSum.decomposeAddEquiv (grade K)).toAddMonoidHom)

/-- The degree-six substitution maps a homogeneous component to the degree-six-scaled
component.  The two additive homomorphisms are compared only on homogeneous generators. -/
theorem literalSexticSubstitution_component (n : ℕ) (p : SexticPlanePoly K) :
    (DirectSum.decompose (grade K) (literalSexticSubstitution K p) (6*n) : Poly K) =
      literalSexticSubstitution K (DirectSum.decompose (planeGrade K) p n) := by
  let ψ : SexticPlanePoly K →+ Poly K := (literalSexticSubstitution K).toAddMonoidHom
  have h : (targetComp K (6*n)).comp ψ = ψ.comp (sourceComp K n) := by
    apply AddMonoidHom.ext
    intro p₀
    refine DirectSum.Decomposition.inductionOn (planeGrade K)
      (motive := fun z : SexticPlanePoly K =>
        ((targetComp K (6*n)).comp ψ) z = (ψ.comp (sourceComp K n)) z)
      ?_ ?_ ?_ p₀
    · simp only [map_zero]
    · intro i x
      have hz := literalSexticSubstitution_homogeneous K i (x : SexticPlanePoly K) x.property
      change (DirectSum.decompose (grade K)
          (literalSexticSubstitution K (x : SexticPlanePoly K)) (6*n) : Poly K) =
        literalSexticSubstitution K (DirectSum.decompose (planeGrade K) (x : SexticPlanePoly K) n)
      by_cases hi : i = n
      · subst i
        rw [DirectSum.decompose_of_mem_same (grade K) hz,
          DirectSum.decompose_of_mem_same (planeGrade K) x.property]
      · have hi' : 6*i ≠ 6*n := by omega
        rw [DirectSum.decompose_of_mem_ne (grade K) hz hi',
          DirectSum.decompose_of_mem_ne (planeGrade K) x.property hi, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  exact DFunLike.congr_fun h p

theorem literalSexticProjectiveIdeal_homogeneous :
    (literalSexticProjectiveIdeal K).IsHomogeneous (planeGrade K) := by
  intro n p hp
  change literalSexticSubstitution K p = 0 at hp
  change literalSexticSubstitution K (DirectSum.decompose (planeGrade K) p n) = 0
  rw [← literalSexticSubstitution_component K n p, hp, DirectSum.decompose_zero]
  rfl

abbrev SexticLiteralQuot := SexticPlanePoly K ⧸ literalSexticProjectiveIdeal K

def literalSexticProjectiveQuotient : SexticPlanePoly K →+* SexticLiteralQuot K :=
  Ideal.Quotient.mk (literalSexticProjectiveIdeal K)

theorem literalSexticProjectiveQuotient_eq_zero_iff (p : SexticPlanePoly K) :
    literalSexticProjectiveQuotient K p = 0 ↔ literalSexticSubstitution K p = 0 := by
  change Ideal.Quotient.mk (literalSexticProjectiveIdeal K) p = 0 ↔ p ∈ literalSexticProjectiveIdeal K
  exact Ideal.Quotient.eq_zero_iff_mem

def literalSexticY0Bar : SexticLiteralQuot K :=
  literalSexticProjectiveQuotient K (planeY K 0)

theorem literalSexticY0Bar_ne_zero : literalSexticY0Bar K ≠ 0 := by
  intro h
  have h0 := (literalSexticProjectiveQuotient_eq_zero_iff K (planeY K 0)).mp h
  rw [literalSexticSubstitution_Y K 0] at h0
  have hA : formA K ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
      (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2)))
  exact hA h0

end EPIPaperISexticProj
