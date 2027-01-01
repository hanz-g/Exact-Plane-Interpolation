import BiranIIOriginalFirstNativeExceptionalTwistPowerLift
import BiranIISchemeModuleAffineCover

/-! The native Rees O(n) in the actual first family is the actual nth power
of the exceptional ideal. The comparison stays over the same multiplication
map into the structure sheaf. -/
namespace BiranII.OriginalFirstNativeExceptionalTwistPowerIso
open CategoryTheory AlgebraicGeometry TopologicalSpace reesAlgebra
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open BiranII.OriginalFirstNativeExceptionalTwistPowerSubopen
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalAffinePower
open BiranII.OriginalFirstNativeExceptionalTwistPowerLift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

private theorem powerLift_app_isIso (n : ℕ) (i : ι)
    (V : (Proj (grade J)).affineOpens)
    (hV : V.val ≤ firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩) :
    IsIso ((firstNativeExceptionalTwistPowerLift J x hx hJ n).app V.val) := by
  let X : Scheme.{u} := Proj (grade J)
  let I : X.IdealSheafData := firstNativeExceptionalIdealSheaf J ^ n
  let M : X.Modules := Proj.twistingSheaf (grade J) (n : ℤ)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let F : M ⟶ O := firstNativeExceptionalPowerToStructure J x hx hJ n
  let f : M ⟶ I.sheaf := firstNativeExceptionalTwistPowerLift J x hx hJ n
  let c : Γ(X,V.val) := (firstNativeExceptionalTwistingCoefficient J V.val (x i)) ^ n
  let m := monomialDegreeOne (hx i)
  let e : Γ(X,V.val) ≃ₗ[Γ(X,V.val)] Γ(M,V.val) :=
    Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (n : ℤ) m
      (monomialDegreeOne_mem_grade (hx i)) V.val hV
  let z : Γ(M,V.val) := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) m
    (monomialDegreeOne_mem_grade (hx i)) V.val hV
  have ht : I.ideal V = Ideal.span ({c} : Set Γ(X,V.val)) ∧
      IsSMulRegular Γ(X,V.val) c :=
    actual_first_native_exceptional_affine_power_regular J (hx i) n V hV
  have hφ : f ≫ I.sheafι = F := actual_first_native_exceptional_twist_power_lift_over_structure J x hx hJ n
  have he (r : Γ(X,V.val)) : I.sheafι.app V.val (f.app V.val (e r)) = r * c := by
    have hh := ConcreteCategory.congr_hom
      (congrArg (fun (h : M ⟶ O) => h.app V.val) hφ) (e r)
    change I.sheafι.app V.val (f.app V.val (e r)) = F.app V.val (e r) at hh
    exact hh.trans ((Scheme.Modules.Hom.app_smul F r z).trans
      (congrArg (r * ·) (actual_first_native_exceptional_twist_power_on_subopen J x hx hJ n i V.val hV)))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_,?_⟩
  · intro a b hab
    obtain ⟨r,rfl⟩ := e.surjective a
    obtain ⟨s,rfl⟩ := e.surjective b
    apply congrArg e
    apply ht.2
    change c * r = c * s
    exact (mul_comm c r).trans ((he r).symm.trans
      ((congrArg (I.sheafι.app V.val) hab).trans ((he s).trans (mul_comm s c))))
  · intro a
    let w : Γ(X,V.val) := I.sheafι.app V.val a
    have hw : w ∈ I.sections V.val := I.sheafι_app_mem V.val a
    rw [I.sections_eq_ideal V, ht.1] at hw
    obtain ⟨r,hr⟩ := (Ideal.mem_span_singleton' (x := w) (y := c)).mp hw
    exact ⟨e r, I.sheafι_app_injective V.val ((he r).trans hr)⟩

theorem actual_first_native_exceptional_twist_power_isIso (n : ℕ) :
    IsIso (firstNativeExceptionalTwistPowerLift J x hx hJ n) := by
  let f := firstNativeExceptionalTwistPowerLift J x hx hJ n
  let U := fun i => firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩
  have hU : (⨆ i, U i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) (fun i : ι => monomialDegreeOne (hx i))
      (irrelevant_eq_span_monomialDegreeOne hJ).le
  exact BiranII.SchemeModuleAffineCover.isIso_of_affine_refinements f U hU
    (powerLift_app_isIso J x hx hJ n)

def originalFirstNativeExceptionalTwistPowerIso (n : ℕ) :
    Proj.twistingSheaf (grade J) (n : ℤ) ≅ (firstNativeExceptionalIdealSheaf J ^ n).sheaf := by
  have := actual_first_native_exceptional_twist_power_isIso J x hx hJ n
  exact asIso (firstNativeExceptionalTwistPowerLift J x hx hJ n)

theorem actual_first_native_exceptional_twist_power_iso_over_structure (n : ℕ) :
    (originalFirstNativeExceptionalTwistPowerIso J x hx hJ n).hom ≫
      (firstNativeExceptionalIdealSheaf J ^ n).sheafι =
      firstNativeExceptionalPowerToStructure J x hx hJ n :=
  actual_first_native_exceptional_twist_power_lift_over_structure J x hx hJ n

end
end BiranII.OriginalFirstNativeExceptionalTwistPowerIso
