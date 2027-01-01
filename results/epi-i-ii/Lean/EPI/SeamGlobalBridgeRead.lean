import EPI.SeamGlobalBridgeRings

/-! Every affine factor is read by the specified marked parameter. The slow coordinate is zero. -/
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
variable (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2)
variable (b : Bool) [CharZero K] [IsAlgClosed K]

theorem evaluate (s : Side) (i₀ : Fin (number s)) (P : Polynomial (Stage U Q i b)) :
    Copies.read (solution U Q i b s) i₀ (Ideal.Quotient.mk _ P) =
      P.eval (algebraMap K (Stage U Q i b) (parameter e s i₀)) := by
  cases s with
  | fast =>
    exact (BridgeProduct.display (rows U Q i b)).evalFast P i₀
  | slow =>
    rw [show parameter e .slow i₀ = 0 from rfl,map_zero]
    exact (BridgeProduct.display (rows U Q i b)).evalSlow P

theorem coordinate_value (s : Side) (j : Fin (number s)) :
    Copies.read (solution U Q i b s) j (Ideal.Quotient.mk _ X) =
      algebraMap K (Stage U Q i b) (parameter e s j) := by
  rw [evaluate,eval_X]

end
end EPI.Incidence.Coble.GlobalBridge
