import EPIPlaneTwistChange
import EPISquareOfLines

/-! Read a plane section along any square over coefficient change. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalOriginalProjectiveGlobalForms
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter BlowBase Bridge
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {n : ℕ}

variable {W : Ten → Fin 2 → R} {U : Ten → Fin 2 → S}
variable (g : Surface U ⟶ Surface W) (p : down U ≫ planeMap σ = g ≫ down W)

def raisedIso (n : ℕ) :
    (pullback g).obj (upstairs W n) ≅ upstairs U n :=
  exchange p (planeTwistIso σ n)

theorem mapped_raised (F : planeGrading R n) :
    (raisedIso σ g p n).hom.app ⊤ (pullTop g _ (raised W F)) = raised U (mapped σ F) := by
  exact (exchange_app p (planeTwistIso σ n) (originalAmbientFormsEquiv R n F)).trans
    (congrArg (pullTop (down U) (Twist S n)) (planeTwistIso_app σ F))

theorem mapped_value (F : planeGrading R n) :
    value (mapped σ F) = MvPolynomial.map σ (value F) :=
  (TauCeti.map_dehomogenize σ (0 : Fin 3) F.val).symm

end
end EPI.Incidence.Coble.Hartogs
