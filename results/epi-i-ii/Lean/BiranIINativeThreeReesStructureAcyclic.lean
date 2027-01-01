import BiranIINativeThreeReesTwistZeroHOne
import BiranIINativeThreeReesTwistZeroHigher

/-! Literal native origin-Rees structure-unit all positive derived
vanishing. The exact original public declaration composes its
independently checked H¹ and all H^(q+2) proofs. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

theorem actual_native_three_rees_unit_higher_zero (q : ℕ) :
    Subsingleton (Cohomology (SheafOfModules.unit (Xr k).ringCatSheaf) (q+1)) := by
  apply (Scheme.Modules.subsingleton_cohomology_congr (Proj.unitIsoTwistingSheafZero (grade k)) _).mpr
  cases q with
  | zero => exact actual_native_three_rees_twist_zero_HOne k
  | succ q => exact actual_native_three_rees_twist_zero_higher k q

end
end BiranII.NativeThreeReesStructureAcyclic
