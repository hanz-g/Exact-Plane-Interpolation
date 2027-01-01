import BiranIINativePushforwardGlobalSectionsCokernel
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Flasque.Basic

/-! Derived H¹ on the exact scheme and actual short exact row. Only the
two pinned derived heads in the 213-module plan are imported: no
RationalFunctions, affine-acyclicity or broader cohomology restore.
Native Γ is identified by the official natural k-linear H⁰ equivalence. -/
namespace BiranII.NativeHOneGlobalCokernel
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPILinearEquivCokernelOfSquare
open BiranII.NativePushforwardGlobalSectionsCokernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
def actualNativeHOneGlobalCokernelOfAcyclicMiddle
    (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₂ : Subsingleton (Cohomology S.X₂ 1)) :
    (Γ(S.X₃,⊤) ⧸ LinearMap.range (nativeActualGroundSectionsMap k S.g)) ≃ₗ[k]
      Cohomology S.X₁ 1 := by
  let δ := cohomologyδBaseLinear k X hS 0 1 rfl
  let m := cohomologyMapBaseLinear k X S.g 0
  have hex : Function.Exact m δ :=
    exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS 0
  have heq : LinearMap.range m = LinearMap.ker δ := by
    ext z
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    exact (hex z).symm
  have hSur : Function.Surjective δ := by
    intro y
    obtain ⟨z,hz⟩ := cohomologyδ_surjective hS 0 1 rfl h₂ y
    exact ⟨z,hz⟩
  let eΓ := linearCokernelEquivOfSquare m (nativeActualGroundSectionsMap k S.g)
    (cohomologyZeroBaseLinearEquiv k X S.X₂) (cohomologyZeroBaseLinearEquiv k X S.X₃)
    (cohomologyZeroBaseLinearEquiv_naturality k X S.g)
  exact eΓ.symm.trans ((Submodule.quotEquivOfEq _ _ heq).trans
    (δ.quotKerEquivOfSurjective hSur))

theorem actual_native_flasque_HOne_subsingleton
    {X : Scheme.{u}} (M : X.Modules) (hM : M.presheaf.IsFlasque) :
    Subsingleton (Cohomology M 1) := by
  let _ : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).obj := hM
  exact TauCeti.Topology.subsingleton_H_succ_of_isFlasque (X := X.toTopCat)
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) 0

end
end BiranII.NativeHOneGlobalCokernel
