import EPIStrictSectionLift
import EPIExceptionalImage

/-! The geometric lifting criterion, on the exceptional twist itself.
The equality on the closed fibre uses the actual base-change map. -/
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

theorem strict_iff (e : Function.Injective v) (hf : f ∈ sections v a)
    (G : planeGrading (D K) a.1.toNat)
    (hG : MvPolynomial.map (residue K) (value G) = f)
    : Normal.Lift v a f w ↔ ∃ s : Γ(strict (movingSites v w) a,⊤),
      ((pullback (transfer (residue K) (separate_motion e w))).map
        (forget (movingSites v w) a)).app ⊤
        ((transfer (residue K) (separate_motion e w)).pullbackSections
          (strict (movingSites v w) a) ⊤ s) =
      (transfer (residue K) (separate_motion e w)).pullbackSections
        (upstairs (marks v w) a.1.toNat) ⊤ (raised (marks v w) G) := by
  refine ⟨?_,fun ⟨s,h⟩ => strict_lift e G hG s h⟩
  intro l
  obtain ⟨r,m,u⟩ := (surface_iff e hf G hG (fun _ => 0)).mp l
  obtain ⟨s,rfl,_⟩ := (image_iff (separate_motion e w) _ r).mp m
  exact ⟨s,((BlowBase.transfer (residue K) (separate_motion e w)).pullbackSections_naturality
    _ ⊤ (forget (movingSites v w) a) s).trans u⟩

end
end EPI.Incidence.Coble.Hartogs
