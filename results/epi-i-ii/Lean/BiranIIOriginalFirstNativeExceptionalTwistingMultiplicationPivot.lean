import BiranIIOriginalFirstNativeExceptionalTwistingMultiplication

namespace BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open scoped AlgebraicGeometry
open reesAlgebra
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

private theorem pivot_local_product (a : J) (z : firstNativeExceptionalInverseVariableChart J a) :
    let U := firstNativeExceptionalInverseVariableChart J a
    let m := monomialDegreeOne a.property
    let s := Proj.toTwistingSheaf (grade J) (n := (1 : ℤ)) (j := 1) rfl U
      ⟨m, monomialDegreeOne_mem_grade a.property⟩
    (Proj.twistingSheaf.mul (grade J) U 1 (-1) s
      (firstNativeExceptionalInverseVariableLocal J a)).val z =
      Localization.mk (gradeZeroEquiv J a : reesAlgebra J) 1 := by
  intro U m s
  let := z.val.isPrime
  rw [Proj.twistingSheaf.mul_apply]
  change (Localization.mk m 1) *
      Localization.mk (gradeZeroEquiv J a : reesAlgebra J) ⟨m, z.property⟩ =
    Localization.mk (gradeZeroEquiv J a : reesAlgebra J) 1
  rw [Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp

theorem actual_first_native_exceptional_twisting_multiplication_pivot (i : ι) :
    let U := firstNativeExceptionalInverseVariableChart J ⟨x i, hx i⟩
    let m := monomialDegreeOne (hx i)
    let s := Proj.toTwistingSheaf (grade J) (n := (1 : ℤ)) (j := 1) rfl U
      ⟨m, monomialDegreeOne_mem_grade (hx i)⟩
    (firstNativeExceptionalTwistingMultiplication J x hx hJ).app U s =
      Proj.sectionsLinearEquivTwistingSheafZero (grade J) U
        (firstNativeExceptionalTwistingCoefficient J U (x i)) := by
  intro U m s
  rw [actual_first_native_exceptional_twisting_multiplication_app,
    actual_first_native_exceptional_inverse_variable_on_chart J x hx hJ i]
  apply Proj.twistingSheaf.ext
  intro z
  have h₁ := pivot_local_product J ⟨x i, hx i⟩ z
  have h₂ := (Proj.sectionsLinearEquivTwistingSheafZero_apply_apply U
    (firstNativeExceptionalTwistingCoefficient J U (x i)) z).trans
      (firstNativeExceptionalTwistingCoefficient_apply J U (x i) z)
  exact h₁.trans h₂.symm

end
end BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
