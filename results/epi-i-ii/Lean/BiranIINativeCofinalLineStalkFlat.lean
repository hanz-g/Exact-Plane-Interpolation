import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-! Actual original native cofinal frames imply flatness of the same
module stalks over the affine base of a flat family. The canonical
Tau Ceti base-stalk module action is used, not an independently
defined scalar action. -/
namespace BiranII.NativeCofinalLineStalkFlat
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cofinal_line_stalk_flat_over_base
    (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Flat (X ↘ Spec (CommRingCat.of R))]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (x : X) :
    Module.Flat R (M.presheaf.stalk x) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    actual_native_cofinal_line_isInvertible M hM
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible M x
  let _ : Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    Module.Flat.of_linearEquiv e.symm
  exact flat_stalk_over_base R M x

end
end BiranII.NativeCofinalLineStalkFlat
