import EPI.SeamGlobalBridgeTest
import EPI.SeamGlobalBridgeProbe

/-! Restriction of an arbitrary algebra point recovers its base and its measured coordinate. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.LocalDisk
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable (r : Resolution V) (Q : NormalBase.Quartics (point e))
variable [CharZero K] [IsAlgClosed K] (s : Side)
variable (j : Index V)

abbrev eqn := equation j.1.2.val Q j.1.1 j.2 s

abbrev testX := localX (eqn Q s j)

abbrev restrictAlg := baseAlg (K:=K) (eqn Q s j)

variable (φ : EquationRing Q s j →ₐ[K] A)

theorem down_test :
    LineScheme.pull φ ≫ piece r Q s j ≫ down r Q s =
      LineScheme.pull (φ.comp (restrictAlg Q s j)) ≫ lower r Q j := by
  rw [← (square r Q s j).w,pull_comp,Category.assoc]
  rfl

theorem variable_test :
    LineScheme.pull φ ≫ piece r Q s j ≫ readout r Q s =
      LineScheme.pull (Polynomial.aeval (φ (testX Q s j)) : Polynomial K →ₐ[K] A) := by
  rw [readout_restrict,LineScheme.pull,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun y : Polynomial K →+* A => Spec.map (CommRingCat.ofHom y))
    (composed (eqn Q s j) φ)

end
end EPI.Incidence.Coble.GlobalBridge
