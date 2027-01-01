import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftAllTwists

/-! There is no need to make the conormal comparison isomorphism part of the input. -/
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



theorem take_motion [Infinite K] (w : Motion K) (i : Function.Injective v)
    (j : Surface (Hartogs.coordinates v) ⟶ Surface (Hartogs.coordinates (movingSites v w)))
    (d : down (Hartogs.coordinates v) ≫ planeMap (residue K) =
      j ≫ down (Hartogs.coordinates (movingSites v w)))
    (z : j.appTop (parameter (movingSites v w) DualNumber.eps) = 0)
    (T : Thickening (parameter (movingSites v w) DualNumber.eps) (Thickening.central j))
    (hp : T.p = Thickening.quotient j)
    (a : Actual v A f) (p : Prime f) (m : MeetsAway C C')
    (c : (planeEquiv i A C.section₀).val = f)
    (c' : (planeEquiv i A' C'.section₀).val = s)
    {u : C.group} (b₀ : ∀ t, ∃ (e : strict v A ≅ (pullback j).obj (strict (movingSites v w) A))
      (M : Presentation C j T (markedLine (separate_motion i w) A) e hp t), C.cls M.row = u) :
    Reading i C C' a s (differential v A f w) u :=
  from_presentations (over_motion w i j d z) T hp p m c' (motion_data w i j d z a c) b₀

end
end EPI.Incidence.Coble.TwoWeights.Lift
