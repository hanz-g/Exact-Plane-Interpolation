import BiranIINativeCentralMultiSeam

/-! Finiteness of the *actual* native central Γ, not merely its
finrank formula. The previously strict central seam equalizer
embeds it into the actual finite old and labelled vertical Γ. -/
namespace BiranII.NativeCentralSectionsFinite
open AlgebraicGeometry CategoryTheory BiranII
open BiranII.NativeCentralMultiSeam BiranII.NativeClosedLineDiagram
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.SelectedClosedLineEqualizerCore
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_central_sections_finite
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    {ι : Type v} [Fintype ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)
    [FiniteDimensional k (nativeClosedGlobalLine I M)]
    [∀ i, FiniteDimensional k (nativeClosedGlobalLine (J i) M)]
    (hEq : SelectedClosedLineEqualizer I J M) :
    FiniteDimensional k Γ(M,⊤) := by
  obtain ⟨e,_⟩ := actual_native_central_sections_multiSeam k I J M hEq
  exact Module.Finite.of_injective e.toLinearMap e.injective
end
end BiranII.NativeCentralSectionsFinite
