import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftMotionComparison

/-! Separate the ring of the infinitesimal model from the geometry of its central embedding. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

attribute [local instance 2600] markedRing
open TangentBase
variable {K : Type u} [Field K] {v : Ten → K × K}
variable {G : Family v R} {ρ : Reduction G.b G.σ v} (P : ∀ w, TangentBase.Slice G ρ w)
variable {A A' : Div} {f s : Bin K} {C : Realized K (strict v A)}
  {C' : Realized K (strict v A')}

open Cusp



variable {u₀ : C.group} {U : Coker v A}


def ReadsModel (b : Ten → R × R) (σ : R →+* K) (x : R)
    (i : Function.Injective v) (C : Realized K (strict v A))
    (C' : Realized K (strict v A')) (a : Actual v A f) (s : Bin K)
    (U : Coker v A) : Prop :=
  ∀ (h : Separated (Hartogs.coordinates b))
    (j : Surface (Hartogs.coordinates v) ⟶ Surface (Hartogs.coordinates b)),
    down (Hartogs.coordinates v) ≫ planeMap σ = j ≫ down (Hartogs.coordinates b) →
    ∀ (ε : Γ(Surface (Hartogs.coordinates b),⊤)), ε = parameter b x →
    ∀ (T : Thickening ε (Thickening.central j)) (hp : T.p = Thickening.quotient j)
      (u : C.group), (∀ t, ∃ (e : strict v A ≅ (pullback j).obj (strict b A))
      (M : Presentation C j T (markedLine h A) e hp t), C.cls M.row = u) →
    Reading i C C' a s U u

theorem reads_moving [Infinite K] (w : Motion K) (i : Function.Injective v)
    (a : Actual v A f) (p : Prime f) (m : MeetsAway C C')
    (c : (planeEquiv i A C.section₀).val = f) (c' : (planeEquiv i A' C'.section₀).val = s) :
    ReadsModel (movingSites v w) (residue K) DualNumber.eps i C C' a s
      (differential v A f w) := by
  intro h j d ε hε T hp u t
  subst ε
  exact take_motion w i j d (Thickening.central_zero j T) T hp a p m c c' t

end
end EPI.Incidence.Coble.TwoWeights.Lift
