import EPIPaperICommonLiftStrictOnCurve

/-! Evaluate the same scalar on an overlap either via the surface or via the divisor. -/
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


theorem on_intersection (x : Γ(Surface (coordinates b),U)) :
    baseMap c (atOpen g l x) = atOpen g s (baseMap f x) :=
  (cut_after g l c x).trans (cut_before g s f (c.le.trans l) x).symm

theorem read_intersection (x : Bin K) :
    baseMap c (restricted_plane τ q g l x) =
      atOpen g s (affineRing (down (coordinates b)) (f.le.trans q) (MvPolynomial.map τ x)) := by
  refine (on_intersection g l s f c _).trans ?_
  exact congrArg (atOpen g s) (cut_after (down (coordinates b)) q f
    (planeRing R (MvPolynomial.map τ x)))

include k in
theorem range_intersection (x : Γ(Surface (coordinates b),V)) :
    atOpen g s (baseMap j x) ∈ (baseMap d').range :=
  ⟨atOpen g k x,on_intersection g k s j d' x⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
