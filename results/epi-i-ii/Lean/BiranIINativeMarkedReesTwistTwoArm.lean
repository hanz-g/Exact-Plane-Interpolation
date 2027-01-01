import BiranIINativeTwoArmLineData
import BiranIINativeMarkedReesGeometry
import BiranIINativeMarkedReesIntersectionDifference
import BiranIINativeMarkedReesPivotFrame
namespace BiranII.NativeMarkedReesTwistTwoArm
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

open BiranII.NativeTwoArmLineData BiranII.NativeMarkedReesGeometry
open BiranII.NativeMarkedReesIntersectionDifference BiranII.NativeMarkedReesPivotFrame

private def twoArmOfConj {Z : Scheme.{u}} (N : Z.Modules) (U V : Z.Opens)
    (hG : U ⊔ V = ⊤ ∧ IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V))
    (eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ N.restrict U.ι)
    (eV : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ N.restrict V.ι)
    (hD : Function.Surjective (fun z : Γ(N,U) × Γ(N,V) =>
      N.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
      N.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2)) :
    NativeTwoArmLineData N :=
  ⟨U,V,hG.1,hG.2.1,hG.2.2.1,hG.2.2.2,eU,eV,hD⟩

/-- Assemble the four independently checked Rees providers without
re-elaborating the native module or its restriction tensors. -/
theorem actual_native_marked_rees_twist_two_arm_data
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (n : ℕ) :
    Nonempty (NativeTwoArmLineData (Proj.twistingSheaf (reesAlgebra.grade J) (n : ℤ))) := by
  refine ⟨twoArmOfConj _ (nativeMarkedPivotOpen J ha) (nativeMarkedPivotOpen J hb) ?_ ?_ ?_ ?_⟩
  · exact actual_native_marked_rees_geometry J ha hb hJ
  · exact actual_native_marked_rees_twist_pivot_frame J ha n
  · exact actual_native_marked_rees_twist_pivot_frame J hb n
  · exact actual_native_marked_rees_intersection_difference J ha hb hJ n

end
end BiranII.NativeMarkedReesTwistTwoArm
