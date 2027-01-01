import BiranIINativePushforwardGlobalSectionsCokernel
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Exact native H¹ connecting image for an arbitrary short exact row.
Unlike the acyclic-middle theorem, this identifies the cokernel of the
ACTUAL global sections map with the range of the actual derived delta;
no vanishing or finite-dimensionality of middle H¹ is assumed. -/
namespace BiranII.NativeHOneCokernelRange
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPILinearEquivCokernelOfSquare
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)

def actualNativeHOneCokernelRange :
    (Γ(S.X₃,⊤) ⧸ LinearMap.range (nativeActualGroundSectionsMap k S.g)) ≃ₗ[k]
      LinearMap.range (cohomologyδBaseLinear k X hS 0 1 rfl) := by
  let δ := cohomologyδBaseLinear k X hS 0 1 rfl
  let m := cohomologyMapBaseLinear k X S.g 0
  have hex : Function.Exact m δ :=
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS 0
  have heq : LinearMap.range m = LinearMap.ker δ := by
    ext z
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    exact (hex z).symm
  let eΓ := linearCokernelEquivOfSquare m (nativeActualGroundSectionsMap k S.g)
    (cohomologyZeroBaseLinearEquiv k X S.X₂) (cohomologyZeroBaseLinearEquiv k X S.X₃)
    (cohomologyZeroBaseLinearEquiv_naturality k X S.g)
  exact eΓ.symm.trans ((Submodule.quotEquivOfEq _ _ heq).trans δ.quotKerEquivRange)

def actualNativeHOneCokernelInclusion :
    (Γ(S.X₃,⊤) ⧸ LinearMap.range (nativeActualGroundSectionsMap k S.g)) →ₗ[k]
      Cohomology S.X₁ 1 :=
  (LinearMap.range (cohomologyδBaseLinear k X hS 0 1 rfl)).subtype.comp
    (actualNativeHOneCokernelRange k S hS).toLinearMap

theorem actual_native_HOne_cokernel_range_injective :
    Function.Injective (actualNativeHOneCokernelInclusion k S hS) :=
  (Submodule.subtype_injective _).comp (actualNativeHOneCokernelRange k S hS).injective

theorem actual_native_HOne_cokernel_range_exact :
    Function.Exact (actualNativeHOneCokernelInclusion k S hS)
      (cohomologyMapBaseLinear k X S.f 1) := by
  let δ := cohomologyδBaseLinear k X hS 0 1 rfl
  let e := actualNativeHOneCokernelRange k S hS
  have hδ : Function.Exact δ (cohomologyMapBaseLinear k X S.f 1) := by
    simpa only [δ,coe_cohomologyδBaseLinear,coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS 0 1 rfl
  intro z
  constructor
  · intro hz
    have hz' : z ∈ LinearMap.range δ := LinearMap.mem_range.mpr ((hδ z).mp hz)
    let w : LinearMap.range δ := ⟨z,hz'⟩
    refine ⟨e.symm w,?_⟩
    exact congrArg (fun y : LinearMap.range δ => (y : Cohomology S.X₁ 1))
      (e.apply_symm_apply w)
  · rintro ⟨q,hq⟩
    have hz' : z ∈ LinearMap.range δ := by
      rw [← hq]
      exact (e q).property
    exact (hδ z).mpr (LinearMap.mem_range.mp hz')

end
end BiranII.NativeHOneCokernelRange
