import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Rigid actual four-ground-line H0 readback: consume the actual native
cohomology equivalences of the already fixed formal closed and fraction
fibres and their physical central/iterated fibres. No physical-family
let telescope, Euler arithmetic or new vanishing assumption. -/
namespace BiranII.NativeFourGroundDegreeZeroReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k L : Type u) [Field k] [Field L]

def NativeFourGroundDegreeZeroReadbackData
    {Z Xclosed Xeta Feta : Scheme.{u}}
    (rZ : Z ⟶ Spec (CommRingCat.of k)) (r0 : Xclosed ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of L)) (rF : Feta ⟶ Spec (CommRingCat.of L))
    (Mcentral : Z.Modules) (M0 : Xclosed.Modules) (Mη : Xeta.Modules) (MF : Feta.Modules) : Prop :=
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
  let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
  Module.Finite k Γ(Mcentral,⊤) ∧ Module.Finite L Γ(MF,⊤) ∧
    Module.finrank k Γ(Mcentral,⊤) = Module.finrank k Γ(M0,⊤) ∧
    Module.finrank L Γ(Mη,⊤) = Module.finrank L Γ(MF,⊤) ∧
    Module.finrank L (Cohomology Mη 0) = Module.finrank L Γ(MF,⊤) ∧
    Module.finrank L (Cohomology Mη 1) = Module.finrank L (Cohomology MF 1)

theorem actual_native_four_ground_degree_zero_readback
    {Z Xclosed Xeta Feta : Scheme.{u}}
    (rZ : Z ⟶ Spec (CommRingCat.of k)) (r0 : Xclosed ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of L)) (rF : Feta ⟶ Spec (CommRingCat.of L))
    (Mcentral : Z.Modules) (M0 : Xclosed.Modules) (Mη : Xeta.Modules) (MF : Feta.Modules)
    (hC : let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
      let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
      ∀ q : ℕ, Nonempty (Cohomology Mcentral q ≃ₗ[k] Cohomology M0 q))
    (hG : let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
      let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
      ∀ q : ℕ, Nonempty (Cohomology Mη q ≃ₗ[L] Cohomology MF q))
    (hFin0 : let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
      Module.Finite k (Cohomology M0 0))
    (hFinη : let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
      Module.Finite L (Cohomology Mη 0)) :
    NativeFourGroundDegreeZeroReadbackData k L rZ r0 reta rF Mcentral M0 Mη MF := by
  classical
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of L)) := ⟨reta⟩
  let _ : Feta.Over (Spec (CommRingCat.of L)) := ⟨rF⟩
  let _ : Module.Finite k (Cohomology M0 0) := hFin0
  let _ : Module.Finite L (Cohomology Mη 0) := hFinη
  let eZ := cohomologyZeroBaseLinearEquiv k Z Mcentral
  let e0 := cohomologyZeroBaseLinearEquiv k Xclosed M0
  let eη := cohomologyZeroBaseLinearEquiv L Xeta Mη
  let eF := cohomologyZeroBaseLinearEquiv L Feta MF
  let c0 : Cohomology Mcentral 0 ≃ₗ[k] Cohomology M0 0 := (hC 0).some
  let cη : Cohomology Mη 0 ≃ₗ[L] Cohomology MF 0 := (hG 0).some
  let cη1 : Cohomology Mη 1 ≃ₗ[L] Cohomology MF 1 := (hG 1).some
  let zRead : Cohomology M0 0 ≃ₗ[k] Γ(Mcentral,⊤) := c0.symm.trans eZ
  let fRead : Cohomology Mη 0 ≃ₗ[L] Γ(MF,⊤) := cη.trans eF
  exact ⟨Module.Finite.equiv zRead,Module.Finite.equiv fRead,
    (eZ.symm.trans (c0.trans e0)).finrank_eq,(eη.symm.trans fRead).finrank_eq,
    fRead.finrank_eq,cη1.finrank_eq⟩
end
end BiranII.NativeFourGroundDegreeZeroReadback
