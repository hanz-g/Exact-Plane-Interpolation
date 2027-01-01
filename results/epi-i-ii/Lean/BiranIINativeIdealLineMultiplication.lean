import BiranIINativeIdealLineMultiplicationRaw
import BiranIINativeSheafifiedRawArrowValue

/-! Sheafify the actual ideal-inclusion multiplication on raw pure
sections. This is the genuine map M⊗I→M for the named native tensor. -/
namespace BiranII.NativeIdealLineMultiplication
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection
open BiranII.NativeIdealLineMultiplicationRaw BiranII.NativeSheafifiedRawArrowValue
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

def nativeIdealLineMultiplication {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :
    siteTensor M I.sheaf ⟶ M :=
  nativeSheafifiedRawArrow (nativeIdealLineMulRawArrow I M)

theorem actual_native_ideal_line_mul_pure {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) (a : Γ(I.sheaf,U)) :
    (nativeIdealLineMultiplication I M).app U (pureSection M I.sheaf U s a) =
      (show Γ(X,U) from I.sheafι.app U a) • s := by
  let G : nativeIdealLineRaw I M ⟶ M.val := nativeIdealLineMulRawArrow I M
  let x : (nativeIdealLineRaw I M).obj (op U) := s ⊗ₜ[Γ(X,U)] a
  exact (actual_native_sheafified_raw_arrow_value G U x).trans
    (actual_native_ideal_line_raw_mul_tmul I M U s a)

end
end BiranII.NativeIdealLineMultiplication
