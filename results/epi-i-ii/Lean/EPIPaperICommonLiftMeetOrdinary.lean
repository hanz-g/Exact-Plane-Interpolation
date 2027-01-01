import EPIPaperICommonLiftOverlapRead

/-! On an ordinary overlap all the required reciprocal coordinates extend in the local chart. -/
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
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
  {b : Ten → R × R} (σ : R →+* K) (τ : K →+* R) (u : σ.comp τ = RingHom.id K)

variable {U V W : (Surface (coordinates b)).Opens}
  (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
  {Z : Scheme.{u}} (g : Z ⟶ Surface (coordinates b))
  {O P Q : Z.Opens} (l : O ≤ g ⁻¹ᵁ U) (k : P ≤ g ⁻¹ᵁ V)
  (s : Q ≤ g ⁻¹ᵁ W) (f : W ⟶ U) (j : W ⟶ V) (c : Q ⟶ O) (d' : Q ⟶ P)


open CentralJets
variable {F : Bin K} (r : restricted_plane τ q g l F = 0)
  {m : Fin 3} (b' : V ≤ down (coordinates b) ⁻¹ᵁ face R m)

include b' k j in
theorem on_infinity :
    ∃ y : Γ(Z,Q), atOpen g s (coordinateChange q f m) * y = 1 ∧
      Reciprocal ((baseMap c).comp (quotient_read _ r)) (baseMap d') y := by
  exact at_infinity (down (coordinates b)) (f.le.trans q) b' j τ _ _
    (atOpen g s) (fun x => read_intersection τ q g l s f c x)
    (range_intersection g k s j d')

end
end EPI.Incidence.Coble.TwoWeights.Lift
