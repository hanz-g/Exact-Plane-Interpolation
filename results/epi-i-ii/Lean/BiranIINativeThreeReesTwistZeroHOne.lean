import BiranIINativeThreeReesQuotientLift
import BiranIINativeHOneGlobalCokernel
import BiranIINativeGenericPointLineFlasque

/-! Native H¹ vanishing of exact Rees O(0), via the actual
generic-line resolution and already checked global quotient
surjectivity. No Čech/derived identification assumption. -/
namespace BiranII.NativeThreeReesStructureAcyclic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesThreeOpenPrimitive
open BiranII.NativeHOneGlobalCokernel BiranII.NativeGenericPointLineFlasque
open BiranII.NativeGenericPointLineResolution BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

theorem actual_native_three_rees_twist_zero_HOne : Subsingleton (Cohomology (O k) 1) := by
  let _ : IsIntegral (Xr k) := nativeReesIntegral k
  let _ : (Xr k).Over (Spec (CommRingCat.of (base k))) :=
    ⟨Proj.toSpecCoeff (grade k)⟩
  have hQ : HasNativeCofinalFrames (O k) := by
    intro V x hx
    exact ⟨V,le_rfl,hx,⟨nativeReesFrame k V⟩⟩
  let R := nativeGenericLineResolutionRow (O k)
  have hR : R.ShortExact := actual_native_generic_line_resolution_shortExact (O k) hQ
  have h₂ : Subsingleton (Cohomology R.X₂ 1) :=
    actual_native_flasque_HOne_subsingleton R.X₂ (actual_native_generic_line_middle_isFlasque (O k))
  let f := nativeActualGroundSectionsMap (base k) R.g
  have hSur : Function.Surjective f :=
    actual_native_three_rees_global_quotient_lift k R.X₂ R.X₃ R.f R.g R.zero hR
  let e := actualNativeHOneGlobalCokernelOfAcyclicMiddle (base k) R hR h₂
  have hz (x : Γ(R.X₃,⊤) ⧸ LinearMap.range f) : x = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range f) x
    exact (Submodule.Quotient.mk_eq_zero (p := LinearMap.range f)).mpr
      (LinearMap.mem_range.mpr (hSur y))
  exact ⟨fun a b => e.symm.injective ((hz (e.symm a)).trans (hz (e.symm b)).symm)⟩


end
end BiranII.NativeThreeReesStructureAcyclic
