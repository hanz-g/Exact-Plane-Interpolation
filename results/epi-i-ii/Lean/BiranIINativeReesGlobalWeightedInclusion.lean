import BiranIINativeReesWeightedInclusion
import BiranIIOriginalFirstNativeExceptionalTwistPowerIso

/-! The same actual native power line comparison preserves the coefficient
inclusion on all global sections constructed from original ideal powers. -/
namespace BiranII.NativeReesGlobalWeightedInclusion
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization reesAlgebra
open BiranII.NativeReesWeightedInclusion
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open BiranII.OriginalFirstNativeExceptionalTwistPowerIso
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.SecondGraphNativeGlobalWeightedSection BiranII.SecondGraphNativeWeightedLinear
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

theorem actual_native_rees_global_weighted_inclusion
    (n : ℕ) (s : ↥(J ^ n)) :
    (firstNativeExceptionalPowerToStructure J x hx hJ n).app ⊤
      (nativeGraphGlobalWeightedSection J n s) = nativeGraphSectionCoeff J s.val := by
  let U := fun i => firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩
  have hU : (⨆ i, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) (fun i : ι => monomialDegreeOne (hx i))
      (irrelevant_eq_span_monomialDegreeOne hJ).le
  apply Proj.ext
  funext z
  have hz : z.val ∈ (⨆ i, U i) := hU.symm ▸ Opens.mem_top z.val
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hz
  apply HomogeneousLocalization.val_injective _
  exact actual_native_rees_weighted_inclusion_value J x hx hJ n s i ⟨z.val,hi⟩

theorem actual_native_rees_global_exceptional_power_inclusion
    (n : ℕ) (s : ↥(J ^ n)) :
    (firstNativeExceptionalIdealSheaf J ^ n).sheafι.app ⊤
      ((originalFirstNativeExceptionalTwistPowerIso J x hx hJ n).hom.app ⊤
        (nativeGraphGlobalWeightedSection J n s)) = nativeGraphSectionCoeff J s.val := by
  let M := Proj.twistingSheaf (grade J) (n : ℤ)
  let I := firstNativeExceptionalIdealSheaf J ^ n
  let O := SheafOfModules.unit (Proj (grade J)).ringCatSheaf
  let e := originalFirstNativeExceptionalTwistPowerIso J x hx hJ n
  let F := firstNativeExceptionalPowerToStructure J x hx hJ n
  have h : e.hom ≫ I.sheafι = F :=
    actual_first_native_exceptional_twist_power_iso_over_structure J x hx hJ n
  have h' := ConcreteCategory.congr_hom
    (congrArg (fun (f : M ⟶ O) => f.app ⊤) h) (nativeGraphGlobalWeightedSection J n s)
  change I.sheafι.app ⊤ (e.hom.app ⊤ (nativeGraphGlobalWeightedSection J n s)) =
    F.app ⊤ (nativeGraphGlobalWeightedSection J n s) at h'
  exact h'.trans (actual_native_rees_global_weighted_inclusion J x hx hJ n s)

end
end BiranII.NativeReesGlobalWeightedInclusion
