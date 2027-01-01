import BiranIINativeSelectedClosedLineLinearEqualizer
import BiranIINativeHOneGlobalCokernel

/-! Degree zero of the genuine native derived cohomology on the two
actual fibres. The given section bound is transported to the very
same closed-line Θ, retaining literal adjunction-unit readback
of every central section. This adds no independent numerical model. -/
namespace BiranII.NativeActualThetaHZeroTransfer
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.SelectedClosedLineEqualizerCore
open BiranII.NativeSelectedClosedLineLinearEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable (k L : Type u) [Field k] [Field L]
variable {X Z : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [Z.Over (Spec (CommRingCat.of L))]
variable {ι : Type w} (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
  (M : X.Modules) (N : Z.Modules)
theorem actual_native_Theta_HZero_of_section_upper
    (hEq : SelectedClosedLineEqualizer I J M)
    (hFinM : Module.Finite k Γ(M,⊤)) (hFinN : Module.Finite L Γ(N,⊤))
    (hUpper : Module.finrank L Γ(N,⊤) ≤ Module.finrank k Γ(M,⊤)) :
    let Θ := nativeSelectedClosedLineDifference k I J M
    FiniteDimensional k (Cohomology M 0) ∧ FiniteDimensional k (LinearMap.ker Θ) ∧
      FiniteDimensional L (Cohomology N 0) ∧
      Module.finrank L (Cohomology N 0) ≤ Module.finrank k (LinearMap.ker Θ) ∧
      ∃ e : Cohomology M 0 ≃ₗ[k] LinearMap.ker Θ,
        ∀ s : Cohomology M 0,
          (e s).val.1 = (nativePushPullLineUnit I.subschemeι M).app ⊤
            (cohomologyZeroBaseLinearEquiv k X M s) ∧
          ∀ i, (e s).val.2 i = (nativePushPullLineUnit (J i).subschemeι M).app ⊤
            (cohomologyZeroBaseLinearEquiv k X M s) := by
  intro Θ
  let _ : Module.Finite k Γ(M,⊤) := hFinM
  let _ : Module.Finite L Γ(N,⊤) := hFinN
  let eM := cohomologyZeroBaseLinearEquiv k X M
  let eN := cohomologyZeroBaseLinearEquiv L Z N
  obtain ⟨e,h⟩ := actual_native_selected_closed_line_linear_equalizer k I J M hEq
  have hu : Module.finrank L (Cohomology N 0) ≤ Module.finrank k (LinearMap.ker Θ) := by
    rw [eN.finrank_eq,← e.finrank_eq]
    exact hUpper
  exact ⟨Module.Finite.equiv eM.symm,Module.Finite.equiv e,
    Module.Finite.equiv eN.symm,hu,eM.trans e,fun s => h (eM s)⟩
end
end BiranII.NativeActualThetaHZeroTransfer
