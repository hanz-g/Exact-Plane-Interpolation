import EPIPaperICriticalProjectiveX0WeightFrame
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen

/-! Actual forms inject into the global sections of the original
polynomial projective twist, even if the coefficient ring is nonreduced.
This direction requires only the true X₀ chart. -/
namespace EPIPaperI.CriticalOriginalProjectiveGlobalFormsInjective
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (R : Type u) [CommRing R]

theorem original_projective_twisting_section_injective (D : ℕ) :
    Function.Injective (Proj.toTwistingSheaf (planeGrading R) (rfl : (D : ℤ) = D) ⊤) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro F hF
  have e := congrArg ((Proj.twistingSheaf (planeGrading R) (D : ℤ)).presheaf.map
      (homOfLE (le_top (a := XZeroOpen R))).op) hF
  rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
    Proj.twistingSheaf.const_eq_zero_iff
      (HomogeneousIdeal.mem_irrelevant_of_mem (planeGrading R) Nat.zero_lt_one (xZero_degree R))] at e
  obtain ⟨a, ha⟩ := e
  exact Subtype.ext (((MvPolynomial.isRegular_X (n := (0 : Fin 3)) (R := R)).pow a
    ).left.mul_left_eq_zero_iff.mp ha)

end
end EPIPaperI.CriticalOriginalProjectiveGlobalFormsInjective
