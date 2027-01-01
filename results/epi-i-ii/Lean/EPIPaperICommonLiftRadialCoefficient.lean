import EPIPaperICommonLiftOnMovingBlowup
import EPIPaperICommonLiftMeetRadius

/-! Verify the three overlap coefficients in the coordinate rings, including the sign of the off-diagonal jet term. -/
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


variable {A : Div} {F : Bin K} (Y : Actual v A F) (D : Div) (w : TestRow A → K)
  (r : restricted_plane τ q g k F = 0)
  (r' : radial_plane τ m h L g l (chartEq v A F u₀ m) = 0)

include u red sites z f r' in
theorem on_exception :
    Radial Y D w ((baseMap c).comp (quotient_read _ r)) (baseMap d')
      (atOpen g s (baseMap j (radiusRing h L m (MvPolynomial.X 0 ^ ordersOf A u₀))))
      (atOpen g s (baseMap j (radiusRing h L m
        (MvPolynomial.map τ (correction w u₀ m)))))
      (atOpen g s (baseMap j (radiusRing h L m (MvPolynomial.X 0 ^ ordersOf D u₀)))) := by
  refine ⟨u₀,m,_,rfl,quotient_read _ r',?_,radial_weight τ m h L g l s j d' _,?_,
    radial_weight τ m h L g l s j d' _⟩
  · intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact on_radius_blow σ τ u m h L e red sites g l z q k s f j c d' p
  exact (on_intersection g l s j d' _).symm

end
end EPI.Incidence.Coble.TwoWeights.Lift
