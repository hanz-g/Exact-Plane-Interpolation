import BiranIINativeReesWeightedCoefficientCancel
import BiranIIOriginalFirstNativeExceptionalPowerMultiplication
import BiranIISecondGraphNativeWeightedLinear

/-! Literal coefficient readback of the native homogeneous global weight-n
section under the same native exceptional ideal inclusion O(n) → O.
This is the geometric evaluation map on the original ideal power, not a
chosen abstract linear equivalence. -/
namespace BiranII.NativeReesWeightedInclusion
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.NativeReesWeightedCoefficientCancel
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalInversePower
open BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open BiranII.SecondGraphNativeGlobalWeightedSection BiranII.SecondGraphNativeWeightedLinear
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

theorem actual_native_rees_weighted_inclusion_value
    (n : ℕ) (s : ↥(J ^ n)) (i : ι)
    (z : firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩) :
    ((((firstNativeExceptionalPowerToStructure J x hx hJ n).app ⊤
      (nativeGraphGlobalWeightedSection J n s)).val ⟨z.val,trivial⟩).val) =
      ((nativeGraphSectionCoeff J s.val).val ⟨z.val,trivial⟩).val := by
  let G := grade J
  let U := firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩
  let z₀ : (⊤ : (Proj G).Opens) := ⟨z.val,trivial⟩
  let P := nativeGraphGlobalWeightedSection J n s
  let v : G n :=
    ⟨⟨Polynomial.monomial n s.val,reesAlgebra.monomial_mem.mpr s.property⟩,
      reesAlgebra.monomial_mem_grade s.property⟩
  let _ := z.val.isPrime
  have hP : P.val z₀ = Localization.mk (v : reesAlgebra J) 1 :=
    Proj.toTwistingSheaf_apply_apply rfl ⊤ v z₀
  have hI := congrArg (fun g : Γ(Proj.twistingSheaf G (-(n : ℤ)),U) => g.val z)
    (actual_first_native_exceptional_inverse_power_on_chart J x hx hJ n i)
  change (firstNativeExceptionalInversePower J x hx hJ n).val z₀ =
      (firstNativeExceptionalInversePowerLocal J ⟨x i,hx i⟩ n).val z at hI
  have hLoc := actual_first_native_exceptional_inverse_power_local_value J ⟨x i,hx i⟩ n z
  have hInv := hI.trans hLoc
  change (firstNativeExceptionalInversePower J x hx hJ n).val z₀ =
      (Localization.mk (gradeZeroEquiv J (x i) : reesAlgebra J)
        (⟨monomialDegreeOne (hx i),z.property⟩ :
          z.val.asHomogeneousIdeal.toIdeal.primeCompl))^n at hInv
  have hMul := actual_first_native_exceptional_power_to_structure_value J x hx hJ n ⊤ P z₀
  change ((((firstNativeExceptionalPowerToStructure J x hx hJ n).app ⊤ P).val z₀).val) =
    P.val z₀ * (firstNativeExceptionalInversePower J x hx hJ n).val z₀ at hMul
  rw [hP,hInv] at hMul
  have hC : ((nativeGraphSectionCoeff J s.val).val z₀).val =
      Localization.mk (gradeZeroEquiv J s.val : reesAlgebra J) 1 := by
    exact (Proj.val_toSpecCoeff_appTop_apply (grade J) s.val z₀).trans
      (congrArg (Localization.mk · 1) (by rw [gradeZeroEquiv_apply,SetLike.GradeZero.coe_algebraMap]))
  exact hMul.trans ((native_rees_weighted_coefficient_cancel J (hx i)
    z.val.asHomogeneousIdeal.toIdeal.primeCompl z.property n s).trans hC.symm)

end
end BiranII.NativeReesWeightedInclusion
