import BiranIIProjectiveAffineOpen
import BiranIINativeCofinalLineOfficialInvertible
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-! Finiteness in every degree for the actual line, over its specified
ground-ring action. In particular the ground need not be a field. -/
namespace BiranII.ExplicitProjectivity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
noncomputable section
universe u
set_option autoImplicit false
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  {p : X ⟶ Spec (.of R)}

theorem Projective.finite (h : Projective p) (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] :
    let _ : X.Over (Spec (.of R)) := ⟨p⟩
    ∀ q : ℕ, Module.Finite R (Cohomology F q) := by
  let _ : X.Over (Spec (.of R)) := ⟨p⟩
  have _ : X.IsProjectiveOver R := h
  exact fun q => finite_cohomology_of_isProjectiveOver R F q

theorem Projective.line (h : Projective p) (F : X.Modules) (fr : HasNativeCofinalFrames F) :
    let _ : X.Over (Spec (.of R)) := ⟨p⟩
    ∀ q : ℕ, Module.Finite R (Cohomology F q) := by
  obtain ⟨fp,qc⟩ := actual_native_cofinal_line_finitePresentation_and_quasicoherent F fr
  exact h.finite F

end
end BiranII.ExplicitProjectivity
