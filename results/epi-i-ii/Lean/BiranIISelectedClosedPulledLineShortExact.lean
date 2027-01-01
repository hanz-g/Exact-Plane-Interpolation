import BiranIINativeFiniteSchematicUnionLineShortExact

/-! The actual selected pullback of the original ambient weighted line:
the same selected schematic union and original pullback object. -/
namespace BiranII.SelectedClosedPulledLineShortExact
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeFiniteSchematicUnionLineRow
open BiranII.NativeFiniteSchematicUnionLineShortExact
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_selected_closed_pulled_line_shortExact
    {X Z : Scheme.{u}} {ι : Type w} [Finite ι] (a : X ⟶ Z)
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (hD : Pairwise (fun i j => J i ⊔ J j = ⊤))
    (hWhole : I ⊓ (⨅ i, J i) = ⊥)
    (N₀ : Z.Modules) (hN₀ : HasNativeCofinalFrames N₀) :
    let M := (Scheme.Modules.pullback a).obj N₀
    ∃ hz : nativeUnionJointMap I J M ≫ nativeUnionDifferenceMap I J M = 0,
      (ShortComplex.mk (nativeUnionJointMap I J M)
        (nativeUnionDifferenceMap I J M) hz).ShortExact :=
  actual_native_finite_schematic_union_line_shortExact I J hD hWhole _
    (pullback_hasNativeCofinalFrames a N₀ hN₀)

end
end BiranII.SelectedClosedPulledLineShortExact
