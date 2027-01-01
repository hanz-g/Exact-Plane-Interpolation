import BiranIIOriginalFirstNativeExceptionalTwistPowerSubopen
import BiranIIOriginalFirstNativeExceptionalAffinePower

/-! The actual global weighted native map factors into the actual n-th
power of the exceptional ideal sheaf, preserving the map to structure. -/
namespace BiranII.OriginalFirstNativeExceptionalTwistPowerLift
open CategoryTheory AlgebraicGeometry TopologicalSpace reesAlgebra
open BiranII.OriginalFirstNativeExceptionalInverseVariable
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open BiranII.OriginalFirstNativeExceptionalPowerMultiplication
open BiranII.OriginalFirstNativeExceptionalTwistPowerSubopen
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalAffinePower
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {A : Type u} [CommRing A] (J : Ideal A)
variable {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J)
variable (hJ : Ideal.span (Set.range x) = J)

private theorem power_to_structure_mem_on_affine (n : ℕ) (i : ι)
    (V : (Proj (grade J)).affineOpens)
    (hV : V.val ≤ firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩)
    (s : Γ(Proj.twistingSheaf (grade J) (n : ℤ), V.val)) :
    (firstNativeExceptionalPowerToStructure J x hx hJ n).app V.val s ∈
      (firstNativeExceptionalIdealSheaf J ^ n).sections V.val := by
  let X : Scheme.{u} := Proj (grade J)
  let I : X.IdealSheafData := firstNativeExceptionalIdealSheaf J ^ n
  let M : X.Modules := Proj.twistingSheaf (grade J) (n : ℤ)
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let f : M ⟶ O := firstNativeExceptionalPowerToStructure J x hx hJ n
  let c := firstNativeExceptionalTwistingCoefficient J V.val (x i)
  let m := monomialDegreeOne (hx i)
  let e := Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (n : ℤ) m
    (monomialDegreeOne_mem_grade (hx i)) V.val hV
  let z := Proj.twistingSheaf.epiThinChartGenerator (n : ℤ) m
    (monomialDegreeOne_mem_grade (hx i)) V.val hV
  obtain ⟨r, hr⟩ := e.surjective s
  change r • z = s at hr
  have he : f.app V.val s = r * c ^ n :=
    (congrArg (f.app V.val) hr.symm).trans
      ((Scheme.Modules.Hom.app_smul f r z).trans (congrArg (r * ·)
        (actual_first_native_exceptional_twist_power_on_subopen J x hx hJ n i V.val hV)))
  have hc : c ^ n ∈ I.sections V.val := by
    rw [I.sections_eq_ideal V]
    have h := (actual_first_native_exceptional_affine_power_regular J (hx i) n V hV).1
    change I.ideal V = Ideal.span ({c ^ n} : Set Γ(X,V.val)) at h
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact he.symm ▸ Ideal.mul_mem_left (I.sections V.val) r hc

theorem actual_first_native_exceptional_power_to_structure_lands_in_power
    (n : ℕ) (U : (Proj (grade J)).Opens)
    (s : Γ(Proj.twistingSheaf (grade J) (n : ℤ), U)) :
    (firstNativeExceptionalPowerToStructure J x hx hJ n).app U s ∈
      (firstNativeExceptionalIdealSheaf J ^ n).sections U := by
  let X : Scheme.{u} := Proj (grade J)
  let M : X.Modules := Proj.twistingSheaf (grade J) (n : ℤ)
  let f := firstNativeExceptionalPowerToStructure J x hx hJ n
  let I : X.IdealSheafData := firstNativeExceptionalIdealSheaf J ^ n
  let W := fun i => firstNativeExceptionalInverseVariableChart J ⟨x i,hx i⟩
  have hcover : (⨆ i, W i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) (fun i : ι => monomialDegreeOne (hx i))
      (irrelevant_eq_span_monomialDegreeOne hJ).le
  apply I.mem_sections_of_forall_exists
  intro z hz
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ z))
  obtain ⟨V,hVa,hzV,hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ U ⊓ W i from ⟨hz,hi⟩)
  let V₀ : X.affineOpens := ⟨V,hVa⟩
  let hVU₀ : V ≤ U ⊓ W i := hVU
  let j : V ⟶ U := homOfLE (hVU₀.trans inf_le_left)
  have hn : f.app V (M.presheaf.map j.op s) = X.presheaf.map j.op (f.app U s) :=
    ConcreteCategory.congr_hom (f.mapPresheaf.naturality j.op) s
  refine ⟨V,j,hzV,?_⟩
  rw [← hn]
  exact power_to_structure_mem_on_affine J x hx hJ n i V₀
    (hVU₀.trans inf_le_right) _

def firstNativeExceptionalTwistPowerLift (n : ℕ) :
    Proj.twistingSheaf (grade J) (n : ℤ) ⟶ (firstNativeExceptionalIdealSheaf J ^ n).sheaf :=
  (firstNativeExceptionalIdealSheaf J ^ n).sheafLift
    (firstNativeExceptionalPowerToStructure J x hx hJ n)
    (actual_first_native_exceptional_power_to_structure_lands_in_power J x hx hJ n)

theorem actual_first_native_exceptional_twist_power_lift_over_structure (n : ℕ) :
    firstNativeExceptionalTwistPowerLift J x hx hJ n ≫ (firstNativeExceptionalIdealSheaf J ^ n).sheafι =
      firstNativeExceptionalPowerToStructure J x hx hJ n :=
  (firstNativeExceptionalIdealSheaf J ^ n).sheafLift_ι _ _

end
end BiranII.OriginalFirstNativeExceptionalTwistPowerLift
