import BiranIINativeWeightedLineKernel

/-! The selected original finite weighted roster and its actual dependent
subtype enumerate exactly the same literal native marked adjunction units.
No points or weights are changed. This equality is the precise domain
submodule bridge to the universal Taylor matrix over the selected roster. -/
namespace BiranII.NativeWeightedTupleKernelSelectedRoster
open AlgebraicGeometry CategoryTheory
open BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_weighted_tuple_kernel_selected_roster
    (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] {ι : Type v}
    (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ) (M : X.Modules) :
    LinearMap.ker (nativeGroundWeightedTupleEval k s J n M) =
      LinearMap.ker (nativeGroundWeightedTupleEval k (Finset.univ : Finset s)
        (fun a : s => J a.val) (fun a : s => n a.val) M) := by
  classical
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    funext a
    exact congrFun h a.val
  · intro h
    funext a
    exact congrFun h (⟨a,Finset.mem_univ a⟩ : (Finset.univ : Finset s))
end
end BiranII.NativeWeightedTupleKernelSelectedRoster
