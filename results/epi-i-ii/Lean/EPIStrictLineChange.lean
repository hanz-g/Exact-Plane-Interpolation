import EPICoefficientsUpstairs
import EPIChangeOfCartierTwist
import EPIStrictInvertible
import EPI.SeamExceptionalWeightBase

/-! Twisted lines compare through the actual marked ideals and their inclusions. -/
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
variable {b : Ten → R × R} {v : Ten → S × S}

theorem strict_change (d : Separated (coordinates b)) (e : Separated (coordinates v))
    (g : Surface (coordinates v) ⟶ Surface (coordinates b))
    (p : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b))
    (q : PlaneBase.change σ (coordinates b) = coordinates v) (a : Div) :
    ∃ k : strict v a ≅ (pullback g).obj (strict b a),
      k.hom ≫ (pullback g).map (forget b a) =
        forget v a ≫ (raisedIso σ g p a.1.toNat).inv :=
  twist_iso g (raisedIso σ g p a.1.toNat).symm
    (ExceptionalWeight.weight_change σ g p.symm q (ordersOf a))
    (ExceptionalWeight.cartier d (ordersOf a)) (ExceptionalWeight.cartier e (ordersOf a))

end
end EPI.Incidence.Coble.Hartogs
