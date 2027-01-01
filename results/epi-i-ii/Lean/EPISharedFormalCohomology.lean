import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Flat base change along k → k⟦t⟧ for the line on the original proper scheme. -/
namespace EPI.Shared.Formal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
universe u

/-- The same comparison in every cohomological degree. -/
noncomputable def baseChange {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π] (L : Y.Modules)
    (hL : HasNativeCofinalFrames L) (n : ℕ) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k)))
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : (pullback π g).Over (Spec (CommRingCat.of (PowerSeries k))) := ⟨pullback.snd π g⟩
    (PowerSeries k ⊗[k] Cohomology L n) ≃ₗ[PowerSeries k]
      Cohomology ((Scheme.Modules.pullback (pullback.fst π g)).obj L) n := by
  intro g overY overR
  let _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  let _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated π
  let _ : L.IsQuasicoherent := (actual_native_cofinal_line_finitePresentation_and_quasicoherent L hL).2
  exact TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv
    (R := k) (R' := PowerSeries k) (X := Y) (Y := pullback π g) (g := pullback.fst π g)
    (IsPullback.of_hasPullback π g) L n

end EPI.Shared.Formal
