import BiranIIOriginalFirstNativeExceptionalTwistPowerPivot
import EPIThinProjTwistLocalFrame

/-! The actual degree-n pivot calculation is stable under restriction
to the same smaller open, in the already-checked native twisting frame. -/
namespace BiranII.OriginalFirstNativeExceptionalTwistPowerSubopen
open CategoryTheory AlgebraicGeometry reesAlgebra
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open BiranII.OriginalFirstNativeExceptionalTwistPowerPivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

theorem actual_first_native_exceptional_twist_power_on_subopen
    (n : ℕ) (i : ι) (V : (Proj (grade J)).Opens)
    (hV : V ≤ firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩) :
    let m := monomialDegreeOne (hx i)
    (firstNativeExceptionalPowerToStructure J x hx hJ n).app V
      (Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) m
        (monomialDegreeOne_mem_grade (hx i)) V hV) =
      (firstNativeExceptionalTwistingCoefficient J V (x i)) ^ n := by
  intro m
  let X : Scheme.{u} := Proj (grade J)
  let M : X.Modules := Proj.twistingSheaf (grade J) (n : ℤ)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let f : M ⟶ O := firstNativeExceptionalPowerToStructure J x hx hJ n
  let U := firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩
  let j : V ⟶ U := homOfLE hV
  let z := firstNativeExceptionalPowerPivotFrame J (hx i) n U
  let zV := firstNativeExceptionalPowerPivotFrame J (hx i) n V
  let t := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) m
    (monomialDegreeOne_mem_grade (hx i)) V hV
  have ht : t = zV := by
    change Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) m
      (monomialDegreeOne_mem_grade (hx i)) V hV =
        firstNativeExceptionalPowerPivotFrame J (hx i) n V
    unfold Proj.twistingSheaf.epiThinChartGenerator firstNativeExceptionalPowerPivotFrame
    rw [Proj.toTwistingSheaf_eq_const]
    apply Proj.twistingSheaf.const_ext
    have h₀ : (-(n : ℤ)).toNat = 0 := by omega
    have h₁ : (n : ℤ).toNat = n := by omega
    simp only [h₀,h₁,pow_zero,one_mul]
    rfl
  have hres : M.presheaf.map j.op z = zV := by
    exact Proj.res_toTwistingSheaf rfl j _
  let r : Γ(X,U) ⟶ Γ(X,V) := X.presheaf.map j.op
  let cU := firstNativeExceptionalTwistingCoefficient J U (x i)
  let cV := firstNativeExceptionalTwistingCoefficient J V (x i)
  have hc : r cU = cV := by
    change X.presheaf.map j.op (firstNativeExceptionalTwistingCoefficient J U (x i)) =
      firstNativeExceptionalTwistingCoefficient J V (x i)
    unfold firstNativeExceptionalTwistingCoefficient
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hφ : f.app U z = cU ^ n :=
    actual_first_native_exceptional_twist_power_pivot J x hx hJ n i
  have hn : f.app V (M.presheaf.map j.op z) = r (f.app U z) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) z
  change f.app V t = cV ^ n
  exact (congrArg (f.app V) (ht.trans hres.symm)).trans
    (hn.trans ((congrArg r hφ).trans ((map_pow r.hom cU n).trans (congrArg (· ^ n) hc))))

end
end BiranII.OriginalFirstNativeExceptionalTwistPowerSubopen
