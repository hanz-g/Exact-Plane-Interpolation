import BiranIINativeClosedImmersionCohomology
import BiranIINativeClosedLineDiagram

/-! Cohomology of a single actual closed component. Its ground is the
literal composite of its closed inclusion and the original ground map.
This small proof has no Option or finite-product elaboration. -/
namespace BiranII.NativeFiniteUnionComponentCohomology
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedImmersionCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

@[instance_reducible]
def nativeClosedIdealActualGround (A : X.IdealSheafData) :
    A.subscheme.Over (Spec (CommRingCat.of k)) :=
  ⟨A.subschemeι ≫ (X ↘ Spec (CommRingCat.of k))⟩

def nativeClosedIdealActualCohomologyEquiv (A : X.IdealSheafData) (M : X.Modules) (d : ℕ) :
    let _ : A.subscheme.Over (Spec (CommRingCat.of k)) := nativeClosedIdealActualGround k A
    Cohomology (nativePushPullLine A.subschemeι M) d ≃ₗ[k]
      Cohomology ((Scheme.Modules.pullback A.subschemeι).obj M) d := by
  intro ground
  let _ : A.subscheme.Over (Spec (CommRingCat.of k)) := ground
  let _ : A.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  exact nativeCohomologyPushforwardBaseLinearEquiv A.subschemeι k
    ((Scheme.Modules.pullback A.subschemeι).obj M) d
end
end BiranII.NativeFiniteUnionComponentCohomology
