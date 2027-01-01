import BiranIINativeHOneGlobalCokernel

/-! Read the actual connecting morphism on a section, before
identifying any of the three terms of the exact sequence. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeHOneGlobalCokernel
open EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₂ : Subsingleton (Cohomology S.X₂ 1))

theorem delta_on_section (z : Γ(S.X₃,⊤)) :
    actualNativeHOneGlobalCokernelOfAcyclicMiddle k S hS h₂
        ((LinearMap.range (nativeActualGroundSectionsMap k S.g)).mkQ z) =
      cohomologyδBaseLinear k X hS 0 1 rfl
        ((cohomologyZeroBaseLinearEquiv k X S.X₃).symm z) := by
  let a := cohomologyZeroBaseLinearEquiv k X S.X₃
  let m := cohomologyMapBaseLinear k X S.g 0
  let e := linearCokernelEquivOfSquare m (nativeActualGroundSectionsMap k S.g)
    (cohomologyZeroBaseLinearEquiv k X S.X₂) a
    (cohomologyZeroBaseLinearEquiv_naturality k X S.g)
  have t : e.symm ((LinearMap.range (nativeActualGroundSectionsMap k S.g)).mkQ z) =
      (LinearMap.range m).mkQ (a.symm z) := by
    apply e.symm_apply_eq.mpr
    exact (congrArg (LinearMap.range (nativeActualGroundSectionsMap k S.g)).mkQ
      (a.apply_symm_apply z)).symm
  unfold actualNativeHOneGlobalCokernelOfAcyclicMiddle
  dsimp only [LinearEquiv.trans_apply]
  rw [t]
  rfl

end
end EPI.ActualNormalConnecting
