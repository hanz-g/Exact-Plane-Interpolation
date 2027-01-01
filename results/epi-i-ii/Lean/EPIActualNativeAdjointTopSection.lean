import EPIActualNativePulledFrameUnit

/-! Adjunction value on actual native pulled top section. This
directly reads the actual native mate, not a chosen scalar basis. -/
noncomputable section
namespace EPI.ActualNativePulledFrameUnit
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_adjoint_apply_top_section {X Y : Scheme.{u}}
    (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (p : M ⟶ (pushforward f).obj N) (s : Γ(M,⊤)) :
    (((pullbackPushforwardAdjunction f).homEquiv M N).symm p).app ⊤
      (actualNativePullSection f M ⊤ s) = p.app ⊤ s := by
  let H := pullbackPushforwardAdjunction f
  let e := (H.homEquiv M N).symm p
  have h : H.unit.app M ≫ (pushforward f).map e = p :=
    (H.homEquiv_unit M N e).symm.trans (Equiv.apply_symm_apply (H.homEquiv M N) p)
  exact congrArg (fun m : M ⟶ (pushforward f).obj N => m.app ⊤ s) h

end EPI.ActualNativePulledFrameUnit
