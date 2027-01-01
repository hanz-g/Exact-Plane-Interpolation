import EPIPaperICommonLiftOnMovingBlowup
import EPIPaperICommonLiftReadRadial

/-! On the actual divisor, the strict polynomial itself vanishes. There is no division by the radius on the curve. -/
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

  (g : Surface (coordinates v) ⟶ Surface (coordinates b))
  (p : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b))
  {a : Div} (k : strict v a ≅ (pullback g).obj (strict b a))
  (y : k.hom ≫ (pullback g).map (forget b a) =
    forget v a ≫ (raisedIso σ g p a.1.toNat).inv)
  (z : g.appTop (parameter b e) = 0)
  (C : Realized K (strict v a)) [IsIntegral (Surface (coordinates v))]
  {V : C.ideal.subscheme.Opens} (l : V ≤ (C.through g) ⁻¹ᵁ (disc h L m).val)
  {H : planeGrading R a.1.toNat} {f : Bin K}
  (hv : MvPolynomial.map σ (Hartogs.value H) = f)
  (cf : (planeEquiv i a C.section₀).val = f)


include y z hv cf in
theorem radius_vanish {x : Bin R}
    (o : Expanded (b u₀) m (ordersOf a u₀) (Hartogs.value H) e x) :
    radial_ambient m h L (C.through g) l
      (PlaneBlowup.strict (b u₀) m (ordersOf a u₀) (Hartogs.value H)) = 0 := by
  have r : (forget v a).app ⊤ C.section₀ = raised (coordinates v) (mapped σ H) :=
    (planeEquiv_eq i a C.section₀ _).mp (by rw [cf,mapped_value,hv])
  let E := on_disc h L m H o
  exact local_vanish g k C.ideal.subschemeι l ((exceptionalPanel h L m).line a) (own_zero C)
    (E.specializes σ g p k y z r) _ (disc_equation h L m H o)

include y z hv cf red sites in
theorem radius_relation {x : Bin R}
    (o : Expanded (b u₀) m (ordersOf a u₀) (Hartogs.value H) e x) :
    radial_plane τ m h L (C.through g) l (chartEq v a f u₀ m) = 0 := by
  have c : (C.through g).appTop (parameter b e) = 0 := by
    rw [Realized.through,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,z,map_zero]
  have t := radius_vanish i σ m h L e g p k y z C l hv cf o
  rw [radial_reduce σ τ m h L e red (C.through g) l c,PlaneBlowup.strict_map,sites,hv] at t
  exact t

end
end EPI.Incidence.Coble.TwoWeights.Lift
