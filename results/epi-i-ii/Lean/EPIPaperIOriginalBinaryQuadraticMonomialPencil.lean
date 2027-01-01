import EPIPaperIOriginalBinaryQuadraticObstructionHyperplane
import Mathlib.Tactic.FinCases

/-! The actual original binary degree-two monomials, symbolically
from the native monomial basis, and the canonical H⁰ map. The
two axis quadratics are independent and the cross quadratic is
not in their span on the actual binary Proj. No finite rank test
or marked numerical certificate is run. -/
namespace EPIPaperI.OriginalBinaryQuadraticMonomialPencil
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (qSection)
open EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
  (actualOriginalBinaryHomogeneousGroundSections actualOriginalBinaryHomogeneousGroundSections_apply)
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private def exponent (j : Fin 3) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2-j.val) + Finsupp.single 1 j.val

private theorem exponent_degree (j : Fin 3) : (exponent j).degree = 2 := by
  simp only [exponent,map_add,Finsupp.degree_single]
  omega

private theorem exponent_injective : Function.Injective exponent := by
  have read (j : Fin 3) : exponent j 1 = j.val := by simp [exponent]
  intro i j h
  exact Fin.ext ((read i).symm.trans
    ((congrArg (fun d : Fin 2 →₀ ℕ => d 1) h).trans (read j)))

def originalBinaryQuadraticMonomialGrade (K : Type u) [Field K] (j : Fin 3) :
    G K 2 :=
  ⟨MvPolynomial.monomial (exponent j) 1,
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_monomial (1 : K) (exponent_degree j))⟩

theorem original_binary_quadratic_monomial_value (K : Type u) [Field K] (j : Fin 3) :
    (originalBinaryQuadraticMonomialGrade K j).1 =
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (2-j.val) *
        MvPolynomial.X (1 : Fin 2) ^ j.val := by
  change MvPolynomial.monomial (exponent j) 1 = _
  simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul,exponent]

theorem original_binary_quadratic_monomials_independent (K : Type u) [Field K] :
    LinearIndependent K (originalBinaryQuadraticMonomialGrade K) := by
  have hb := (MvPolynomial.basisMonomials (Fin 2) K).linearIndependent.comp exponent exponent_injective
  apply LinearIndependent.of_comp (Submodule.subtype (G K 2))
  change LinearIndependent K (fun j : Fin 3 => MvPolynomial.monomial (exponent j) (1 : K))
  simpa only [Function.comp_def,MvPolynomial.coe_basisMonomials] using hb

private def axes (j : Fin 2) : Fin 3 := ⟨2*j.val,by omega⟩

private theorem axes_injective : Function.Injective axes := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change 2*i.val = 2*j.val at h'
  omega

theorem original_binary_axis_monomials_independent (K : Type u) [Field K] :
    LinearIndependent K (fun j : Fin 2 =>
      if j = 0 then originalBinaryQuadraticMonomialGrade K 0
        else originalBinaryQuadraticMonomialGrade K 2) := by
  have he : (fun j : Fin 2 =>
      if j = 0 then originalBinaryQuadraticMonomialGrade K 0
        else originalBinaryQuadraticMonomialGrade K 2) =
      originalBinaryQuadraticMonomialGrade K ∘ axes := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact (original_binary_quadratic_monomials_independent K).comp axes axes_injective

theorem original_binary_cross_quadratic_not_in_axis_pencil (K : Type u) [Field K] :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    let q := fun j : Fin 3 => qSection K
      (originalBinaryQuadraticMonomialGrade K j).1 (originalBinaryQuadraticMonomialGrade K j).2
    q 1 ∉ Submodule.span K (Set.range (fun j : Fin 2 => if j = 0 then q 0 else q 2)) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  intro q
  let e := actualOriginalBinaryHomogeneousGroundSections K 2
  have heq : q = e.toLinearMap ∘ originalBinaryQuadraticMonomialGrade K := by
    funext j
    exact (actualOriginalBinaryHomogeneousGroundSections_apply K
      (originalBinaryQuadraticMonomialGrade K j)).symm
  have hLI : LinearIndependent K q := by
    rw [heq]
    exact (original_binary_quadratic_monomials_independent K).map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
  have hn : (1 : Fin 3) ∉ Set.range axes := by
    rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change 2*j.val = 1 at h
    omega
  have hNot := hLI.notMem_span_image hn
  have hAxisEq : (fun j : Fin 2 => if j = 0 then q 0 else q 2) = q ∘ axes := by
    funext j
    fin_cases j <;> rfl
  rw [hAxisEq,Set.range_comp]
  exact hNot

end
end EPIPaperI.OriginalBinaryQuadraticMonomialPencil
