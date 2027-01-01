import EPIPaperICommonLiftCentralReadings
import EPIPaperICommonFinitePrescribed
import EPIPaperICommonReadJoint
import EPIPaperICommonApplicationExactPoleReading
import EPIPaperICommonReadOnPair

/-! Both curves have model-independent readings before the orders are chosen -/

namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.PlaneBase EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.TangentBase (Family Reduction)
attribute [local instance] Hartogs.over
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.SectionCurve (Numerical)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FastCurve
attribute [local instance 2100] Field.toCommRing

open MarkedSmooth (Charts BothRows obstruction both_rows)


open SmoothingWithArcs CentralJets
attribute [local instance] overClosed
open Disk

section
/-! One choice of readings with central frames suffices for all twists and extension classes -/
theorem fixed_surjection {i : Function.Injective v} {A B : Div}
    {C : Realized K (Hartogs.strict v A)} {G : Realized K (Hartogs.strict v B)}
    {a : Actual v A f} (g : C.group ≃ₗ[K] Coker v A) (j : Motion K → C.group)
    (o : Function.Surjective (differential v A f))
    (e : ∀ w, g (j w) = differential v A f w)
    (h : ∀ w, FixedReading i C G a s (differential v A f w) (j w)) :
    ∃ L : Readings i C G a s g, ∀ x D T, CentralAtlas (L.charts x D T) := by
  have t : ∀ r, FixedReading i C G a s (g r) r := by
    intro r
    obtain ⟨w,u⟩ := o (g r)
    have y := h w
    rwa [u,g.injective ((e w).trans u)] at y
  unfold FixedReading at t
  choose r d l using t
  choose L m using l
  exact ⟨⟨r,d,L,fun x D T => (m x D T).1⟩,fun x D T => (m x D T).2⟩
end

section
/-! The prescribed simultaneous tests use the same ordinary frames on both central curves -/
theorem fixed_paired [PerfectField K] [Infinite K]
    (C : Realized K (Hartogs.strict v fast)) (B : Realized K (Hartogs.strict v slow))
    (F : Family v R) (m : Function.Injective v) (X : Actual v fast f) (G : Actual v slow s)
    [IsIntegral C.ideal.subscheme] [IsIntegral B.ideal.subscheme]
    (u : Function.Surjective (jointMap v f s)) (pr : Prime f) (ps : Prime s)
    (sep : ¬ f ∣ s) (k : MeetsAway C B)
    (x : (planeEquiv m fast C.section₀).val = f) (y : (planeEquiv m slow B.section₀).val = s)
    (z : AllFrames v f s) (h : TangentBase.Matched v f s C B F) :
    ∃ (g : C.group → Coker v fast) (l : B.group → Coker v slow)
      (E : Readings m C B X s g) (J : Readings m B C G f l),
      Prescribed E J ∧ (∀ x D T, CentralAtlas (E.charts x D T)) ∧
        (∀ x D T, CentralAtlas (J.charts x D T)) := by
  obtain ⟨A,P,_⟩ := h.data
  obtain ⟨L,Q,r,t,j⟩ := marked_joint P C B X G (control m z C B)
  have : ∀ w, IsClosedImmersion (P w).model.direction.j := fun w => (P w).model.isClosed
  have := CentreCohomology.integral (Hartogs.separate F.distinct)
  let d := fun w => (P w).model.direction
  obtain ⟨g,l,gx,ly,b⟩ := conormal_tests C B d L Q m X G pr sep j
  obtain ⟨uf,us⟩ := projected_onto u
  obtain ⟨E,hE⟩ := fixed_surjection g _ uf gx (fixed_velocity P C B X pr k x y L r)
  obtain ⟨J,hJ⟩ := fixed_surjection l _ us ly (fixed_velocity P B C G ps k.symm y x Q t)
  exact ⟨_,_,E,J,prescribe (pr.irreducible.isRelPrime_iff_not_dvd.mpr sep)
    d L Q gx ly b E J,hE,hJ⟩
end

section
/-! Exact common frames and simultaneous jet tests for the realized marked pair -/
open Applications Branch

theorem fixed_on_pair [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (H : LocalModel e v f s P Z) (l : Numerical v f s)
    (o : Crossing.One v 67 f 6 s P) (a : MarkedMeet.Crossing v f s P) (all : EveryPair v f s) :
    ∃ A : MarkedRows v f s, A.fixedFast ∧ ∀ y D T, CentralAtlas (A.S.charts y D T) := by
  obtain ⟨m,C,B,p,q,r,u,w⟩ := l.pair.matched
  have k := meet_at p q o a
  have hf := integral_actual m H.fast_smooth.actual C H.fast_prime
  have hs := integral_actual m H.smooth.actual B H.slow_prime
  obtain ⟨x,y,z,t,i,j⟩ := all m C B H.fast_smooth.actual H.smooth.actual p q hf hs k
  obtain ⟨g,l,E,J,h,d,b⟩ := fixed_paired C B _ m H.fast_smooth.actual H.smooth.actual
    H.onto H.fast_prime H.slow_prime H.separate.1 k r u (all_frames H) w
  exact ⟨⟨m,C,B,H.fast_smooth.actual,H.smooth.actual,p,q,r,u,hf,hs,k,
    x,y,z,t,i,j,g,l,E,J,h⟩,d,b⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Lift
