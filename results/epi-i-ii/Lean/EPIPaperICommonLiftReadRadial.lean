import EPIPaperICommonLiftOnMovingBlowup
import EPIPaperICommonLiftChartReduction

/-! All coefficients on the radial chart can be reduced before reading. The transition to the affine chart is the specified blow-up map. -/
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


def radial_ambient : Bin R →+* Γ(Z,V) :=
  (atOpen g l).comp (radiusRing h L m)

def radial_plane : Bin K →+* Γ(Z,V) :=
  (radial_ambient m h L g l).comp (MvPolynomial.map τ)

include red z in
theorem radial_reduce (p : Bin R) :
    radial_ambient m h L g l p = radial_plane τ m h L g l (MvPolynomial.map σ p) := by
  apply from_reduction σ τ e (radial_ambient m h L g l) red _ p
  change atOpen g l (radiusRing h L m (MvPolynomial.C e)) = 0
  rw [← base_radial]
  exact closed_zero g l z

include u red sites z in
theorem radial_blow (p : Bin K) :
    atOpen g l (affineRing (down (coordinates b)) (in_front h L m) (MvPolynomial.map τ p)) =
      radial_plane τ m h L g l (PlaneBlowup.blow (v u₀) m p) := by
  rw [affine_radial]
  refine (radial_reduce σ τ m h L e red g l z _).trans ?_
  rw [chart_reduction,sites,lift_back σ τ u]

end
end EPI.Incidence.Coble.TwoWeights.Lift
