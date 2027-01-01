import EPIPaperICommonLiftChosenVelocity
import EPIPaperICommonLiftDescendEquation

/-! Specialize the strict equation using its forgetful square. No cancellation on the curve is required. -/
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
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over
variable {S : Type u} [CommRing S] (σ : R →+* S)
  {b : Ten → R × R} {v : Ten → S × S}
  (g : Surface (coordinates v) ⟶ Surface (coordinates b))
  (p : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b))
  {a : Div} (k : strict v a ≅ (pullback g).obj (strict b a))
  (y : k.hom ≫ (pullback g).map (forget b a) =
    forget v a ≫ (raisedIso σ g p a.1.toNat).inv)
  {H : planeGrading R a.1.toNat} {ε : Γ(Surface (coordinates b),⊤)} (z : g.appTop ε = 0)
  {P : Panel b} (E : P.Equation a H ε)


include y z in
theorem Panel.Equation.specializes {s : Γ(strict v a,⊤)}
    (m : (forget v a).app ⊤ s = raised (coordinates v) (mapped σ H)) :
    g.pullbackSections (strict b a) P.domain E.eqn =
      k.hom.app (g ⁻¹ᵁ P.domain)
        ((strict v a).presheaf.map (g ⁻¹ᵁ P.domain).leTop.op s) := by
  have := forget_mono v a
  have a₀ : g ⁻¹ᵁ P.domain ≤ g ⁻¹ᵁ P.domain := le_rfl
  have t := drop_error g a₀ z (forget b a) (raised (coordinates b) H) E.eqn
    (E.off • ((coordinateFrame R P.coord a.1.toNat).over (down (coordinates b)) P.inside).section₀)
    E.record
  exact (g.pullbackSectionsLE_self (strict b a) P.domain E.eqn).symm.trans
    (descend g a₀ (forget b a) (forget v a) k (raisedIso σ g p a.1.toNat) y
      ((mapped_raised σ g p H).trans m.symm) t)

end
end EPI.Incidence.Coble.TwoWeights.Lift
