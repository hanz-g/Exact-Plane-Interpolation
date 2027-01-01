import BiranIINativeFiniteSchematicUnionLineSections

/-! Fixed genuine native sections on a selected pulled module. This avoids
re-elaborating the full original geometry in the dependent equalizer proof. -/
namespace BiranII.SelectedClosedLineEqualizerCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open BiranII.NativeClosedLineDiagram BiranII.NativeFiniteSchematicUnionLineSections
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def SelectedClosedLineEqualizer
    {X : Scheme.{u}} {ι : Type w} (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (M : X.Modules) : Prop :=
    let U : X.Opens := ⊤
    let A := nativePushPullLine I.subschemeι M
    let B (i : ι) := nativePushPullLine (J i).subschemeι M
    let c (i : ι) := actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M
    let e (i : ι) := actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M
    ∀ (x : Γ(A,U)) (y : ∀ i : ι, Γ(B i,U)),
      (∀ i, (c i).app U x = (e i).app U (y i)) ↔
        ∃! s : Γ(M,U), (nativePushPullLineUnit I.subschemeι M).app U s = x ∧
          ∀ i, (nativePushPullLineUnit (J i).subschemeι M).app U s = y i

theorem actual_selected_closed_pulled_line_equalizer
    {X Z : Scheme.{u}} {ι : Type w} [Finite ι] (a : X ⟶ Z) (I : X.IdealSheafData)
    (J : ι → X.IdealSheafData) (hD : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥) (N₀ : Z.Modules) (hN₀ : HasNativeCofinalFrames N₀) :
    SelectedClosedLineEqualizer I J ((Scheme.Modules.pullback a).obj N₀) :=
  actual_finite_schematic_union_native_line_sections I J hD hWhole _
    (pullback_hasNativeCofinalFrames a N₀ hN₀) ⊤

end
end BiranII.SelectedClosedLineEqualizerCore
