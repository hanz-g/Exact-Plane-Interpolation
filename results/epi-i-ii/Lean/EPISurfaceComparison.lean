import EPIStrictSectionLift
import EPIComparisonEquation

/-! Read a fixed central equation on the test surface. It is enough to
give a commuting square, a map of twists and a match on the central fibre. -/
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

variable {X Y : Scheme.{u}} {N : Y.Modules}

variable {R S : Type u} [CommRing R] [CommRing S]

def AtMark (σ : R →+* S) {b : Ten → R × R} (d : Separated (coordinates b))
    (j : X ⟶ Y) (s : Γ((pullback j).obj N,⊤)) (a : Div) (G : planeGrading R a.1.toNat) :
    Prop :=
  Match j s (BlowBase.transfer σ d) (forget b a) (raised (coordinates b) G)

theorem contract_match [IsDomain S] (σ : R →+* S)
    {b : Ten → R × R} (d : Separated (coordinates b))
    {j : X ⟶ Y} {s : Γ((pullback j).obj N,⊤)}
    (a : Div) (G : planeGrading R a.1.toNat)
    (m : AtMark σ d j s a G)
    (p : ∃ r : Γ(N,⊤), j.pullbackSections N ⊤ r = s) :
    ∃ F : Bin R, F.totalDegree ≤ a.1.toNat ∧
      MvPolynomial.map σ F = MvPolynomial.map σ (value G) ∧ Smoothing.tests a b F = 0 := by
  obtain ⟨z,h⟩ := Match.extend m p
  refine contract σ d G _ (fun _ => 0) (forget_vanish d _ z) ?_
  exact ((BlowBase.transfer σ d).pullbackSections_naturality _ ⊤
    (forget b a) z).symm.trans h


def Reads (e : Function.Injective v) (w : Motion K)
    (j : X ⟶ Y) (s : Γ((pullback j).obj N,⊤)) (a : Div) (f : Bin K) : Prop :=
  ∃ G : planeGrading (D K) a.1.toNat,
    MvPolynomial.map (residue K) (value G) = f ∧
    AtMark (residue K) (separate_motion e w) j s a G

theorem reads_lift {e : Function.Injective v} {j : X ⟶ Y}
    {s : Γ((pullback j).obj N,⊤)} (hs : Reads e w j s a f)
    (p : ∃ r : Γ(N,⊤), j.pullbackSections N ⊤ r = s) :
    Normal.Lift v a f w := by
  obtain ⟨G,hG,u⟩ := hs
  obtain ⟨F,hF,k,t⟩ := contract_match (residue K) (separate_motion e w) a G u p
  exact PlaneLift.lift ⟨F,hF,k.trans hG,t⟩

end
end EPI.Incidence.Coble.Hartogs
