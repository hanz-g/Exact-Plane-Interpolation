import BiranIIOriginalFirstNativeExceptionalPowerMultiplication
import BiranIIOriginalFirstNativeExceptionalTwistingMultiplicationPivot

/-! The original degree n homogeneous pivot frame is mapped to the n-th
power of the same structural coefficient on the true native chart. -/
namespace BiranII.OriginalFirstNativeExceptionalTwistPowerPivot
open CategoryTheory AlgebraicGeometry HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalInversePower
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

def firstNativeExceptionalPowerPivotFrame
    {a : A} (ha : a ∈ J) (n : ℕ) (U : (Proj (grade J)).Opens) :
    Γ(Proj.twistingSheaf (grade J) (n : ℤ), U) :=
  Proj.toTwistingSheaf (grade J) (n := (n : ℤ)) (j := n) rfl U
    ⟨(monomialDegreeOne ha) ^ n,
      by simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using
        SetLike.pow_mem_graded n (monomialDegreeOne_mem_grade ha)⟩

theorem actual_first_native_exceptional_twist_power_pivot
    (n : ℕ) (i : ι) :
    let U := firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩
    (firstNativeExceptionalPowerToStructure J x hx hJ n).app U
        (firstNativeExceptionalPowerPivotFrame J (hx i) n U) =
      (firstNativeExceptionalTwistingCoefficient J U (x i)) ^ n := by
  intro U
  let m := monomialDegreeOne (hx i)
  let z₁ := Proj.toTwistingSheaf (grade J) (n := (1 : ℤ)) (j := 1) rfl U
    ⟨m, monomialDegreeOne_mem_grade (hx i)⟩
  let s₁ := firstNativeExceptionalInverseVariableLocal J ⟨x i,hx i⟩
  let zₙ := firstNativeExceptionalPowerPivotFrame J (hx i) n U
  let c := firstNativeExceptionalTwistingCoefficient J U (x i)
  apply Proj.ext
  funext z
  let pt : U := ⟨z.val,z.property⟩
  apply HomogeneousLocalization.val_injective _
  have h₁ : (firstNativeExceptionalTwistingMultiplication J x hx hJ).app U z₁ =
      Proj.sectionsLinearEquivTwistingSheafZero (grade J) U c :=
    actual_first_native_exceptional_twisting_multiplication_pivot J x hx hJ i
  have h₁' := congrArg (fun (s : Γ(Proj.twistingSheaf (grade J) 0, U)) => s.val pt) h₁
  rw [actual_first_native_exceptional_twisting_multiplication_app,
    actual_first_native_exceptional_inverse_variable_on_chart] at h₁'
  change z₁.val pt * s₁.val pt = (c.val pt).val at h₁'
  have hF : zₙ.val pt = (z₁.val pt) ^ n := by
    simp only [zₙ, z₁, firstNativeExceptionalPowerPivotFrame, Proj.toTwistingSheaf_apply_apply,
      Localization.mk_pow, one_pow]
    rfl
  have hN := actual_first_native_exceptional_power_to_structure_value J x hx hJ n U zₙ pt
  rw [actual_first_native_exceptional_inverse_power_on_chart] at hN
  have hs := actual_first_native_exceptional_inverse_power_local_value J ⟨x i,hx i⟩ n pt
  have hC : ((c ^ n).val pt).val = ((c.val pt).val) ^ n := by
    change ((c.val pt) ^ n).val = ((c.val pt).val) ^ n
    exact HomogeneousLocalization.val_pow _ _
  change (((firstNativeExceptionalPowerToStructure J x hx hJ n).app U zₙ).val pt).val =
    ((c ^ n).val pt).val
  exact hN.trans ((congrArg₂ (· * ·) hF hs).trans
    ((mul_pow _ _ _).symm.trans ((congrArg (· ^ n) h₁').trans hC.symm)))

end
end BiranII.OriginalFirstNativeExceptionalTwistPowerPivot
