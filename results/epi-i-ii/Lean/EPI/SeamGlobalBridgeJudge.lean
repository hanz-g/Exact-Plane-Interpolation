import EPI.SeamGlobalBridgeAmbient

/-! Equality in the glued scheme is exactly the ambient agreement and equality of the measured variable. -/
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
variable (j : Index V) (φ : EquationRing Q s j →ₐ[K] A)
variable (k' : Index V) (ψ : EquationRing Q s k' →ₐ[K] A)

omit [CharZero K] [IsAlgClosed K] in
theorem parameter_eq (a b : A) :
    LineScheme.pull (Polynomial.aeval a : Polynomial K →ₐ[K] A) =
    LineScheme.pull (Polynomial.aeval b : Polynomial K →ₐ[K] A) ↔ a = b := by
  refine ⟨fun t => ?_,fun t => by rw [t]⟩
  simpa only [Polynomial.aeval_X] using DFunLike.congr_fun (pull_injective t) Polynomial.X

theorem tested :
    LineScheme.pull φ ≫ piece r Q s j = LineScheme.pull ψ ≫ piece r Q s k' ↔
      MixedInverse.Agrees (ambient Q s j φ) (ambient Q s k' ψ) ∧
        φ (testX Q s j) = ψ (testX Q s k') := by
  rw [joint]
  apply and_congr
  · rw [← cancel_mono (normalization r Q).hom,
      Category.assoc _ (down r Q s),Category.assoc _ (down r Q s),to_piece,to_piece]
    exact LineScheme.compare (U:=j.1.2.val) (W:=k'.1.2.val) (Q:=Q) (Q':=Q)
      (i:=j.1.1) (k:=k'.1.1) (under Q s j φ) (under Q s k' ψ)
  · rw [Category.assoc,Category.assoc,variable_test,variable_test,parameter_eq]

end
end EPI.Incidence.Coble.GlobalBridge
