import EPIExceptionalTwist

/-! The restriction of a strict section on the moving surface determines
a dual-number lifting of its central plane equation. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {w : Motion K} {a : Div} {f : Bin K}

theorem strict_lift (e : Function.Injective v)
    (G : planeGrading (D K) a.1.toNat)
    (hG : MvPolynomial.map (residue K) (value G) = f)
    (s : Γ(strict (movingSites v w) a,⊤))
    (red : ((pullback (transfer (residue K) (separate_motion e w))).map
        (forget (movingSites v w) a)).app ⊤
        ((transfer (residue K) (separate_motion e w)).pullbackSections
          (strict (movingSites v w) a) ⊤ s) =
      (transfer (residue K) (separate_motion e w)).pullbackSections
        (upstairs (marks v w) a.1.toNat) ⊤ (raised (marks v w) G)) :
    Normal.Lift v a f w := by
  refine surface_lift e G hG _ (fun _ => 0)
    (forget_vanish (separate_motion e w) _ s) ?_
  exact ((transfer (residue K) (separate_motion e w)).pullbackSections_naturality
    _ ⊤ (forget (movingSites v w) a) s).symm.trans red

end
end EPI.Incidence.Coble.Hartogs
