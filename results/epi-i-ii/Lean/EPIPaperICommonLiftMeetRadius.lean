import EPIPaperICommonLiftOnMovingBlowup
import EPIPaperICommonLiftMeetOrdinary

/-! The homomorphisms of regular functions on the two opens agree on the overlap after the prescribed blow-up substitution. -/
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

open CentralJets
variable {u₀ : Ten} (m : Fin 2) (h : Separated (coordinates b))
  (L : ProjectiveMarks.Window (coordinates b) u₀)
  (e : R) (red : ∀ r, ∃ y, r = τ (σ r) + e*y)
  (sites : (σ (b u₀).1,σ (b u₀).2) = v u₀)
  {Z : Scheme.{u}} (g : Z ⟶ Surface (coordinates b))
  {V : Z.Opens} (l : V ≤ g ⁻¹ᵁ (disc h L m).val) (z : g.appTop (parameter b e) = 0)

variable {U W : (Surface (coordinates b)).Opens}
  (q : U ≤ down (coordinates b) ⁻¹ᵁ face R 0)
  {O Q : Z.Opens} (k : O ≤ g ⁻¹ᵁ U) (s : Q ≤ g ⁻¹ᵁ W)
  (f : W ⟶ U) (j : W ⟶ (disc h L m).val) (c : Q ⟶ O) (d' : Q ⟶ V)


include u red sites z f j s in
theorem on_radius_blow (x : Bin K) :
    baseMap c (restricted_plane τ q g k x) =
      baseMap d' (radial_plane τ m h L g l (PlaneBlowup.blow (v u₀) m x)) := by
  have r := radial_blow σ τ u m h L e red sites g l z x
  refine (read_intersection τ q g k s f c x).trans ?_
  rw [← r]
  exact (read_intersection τ (in_front h L m) g l s j d' x).symm

theorem radial_weight (n : ℕ) :
    atOpen g s (baseMap j (radiusRing h L m (MvPolynomial.X 0 ^ n))) =
      baseMap d' (radial_plane τ m h L g l (MvPolynomial.X 0 ^ n)) := by
  refine (on_intersection g l s j d' _).symm.trans ?_
  change _ = baseMap d' (atOpen g l (radiusRing h L m
    (MvPolynomial.map τ (MvPolynomial.X 0 ^ n))))
  rw [map_pow (MvPolynomial.map τ),MvPolynomial.map_X]

end
end EPI.Incidence.Coble.TwoWeights.Lift
