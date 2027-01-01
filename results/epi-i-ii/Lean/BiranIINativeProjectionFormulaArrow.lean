import BiranIINativeSheafifiedRawArrowValue
import BiranIINativeProjectionPresheafArrow

/-! Sheafify the already defined exact native projection pairing. Its
pure section readback is the sheafification adjunction triangle, so
this is the true map, not merely a local trivialization iso. -/
namespace BiranII.NativeProjectionFormulaArrow
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open BiranII.NativeProjectionSectionLinear BiranII.NativeProjectionPresheafArrow
open BiranII.NativeSheafifiedRawArrowValue
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

def nativeProjectionFormulaArrow {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules) :
    siteTensor T ((pushforward p).obj M) ⟶ projectionTarget p T M :=
  nativeSheafifiedRawArrow (nativeProjectionRawArrow p T M)

theorem actual_native_projection_formula_on_pure
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    (U : Y.Opens) (s : Γ(T,U)) (m : Γ((pushforward p).obj M,U)) :
    (nativeProjectionFormulaArrow p T M).app U (pureSection T ((pushforward p).obj M) U s m) =
      (show Γ(projectionTarget p T M,U) from
        pureSection ((pullback p).obj T) M (p ⁻¹ᵁ U)
          (actualNativePullSection p T U s) (show Γ(M,p ⁻¹ᵁ U) from m)) := by
  let G : nativeProjectionRaw p T M ⟶ (projectionTarget p T M).val :=
    nativeProjectionRawArrow p T M
  let x : (nativeProjectionRaw p T M).obj (op U) := s ⊗ₜ[Γ(Y,U)] m
  change (nativeSheafifiedRawArrow G).val.app (op U) ((eta (nativeProjectionRaw p T M)).app (op U) x) = _
  exact (actual_native_sheafified_raw_arrow_value G U x).trans
    (actual_native_projection_raw_arrow_pure p T M U s m)

end
end BiranII.NativeProjectionFormulaArrow
