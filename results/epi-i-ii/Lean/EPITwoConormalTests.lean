import EPIJointConormalRow
import EPIArcDetectsDirections

/-! Read arbitrary conormal extension classes by finite plane tests,
with no choice of coordinates on the normal spaces in the conclusion. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {M N : X.Modules}
variable (C : Realized K M) (B : Realized K N)


open EPI.ExtRow EPI.ExtRow.Thickening EPI.ActualNormalConnecting.Realized
variable {v : Ten → K × K} {f s : Bin K}


open ArcDifference
variable {Y : Scheme.{u}} {i : X ⟶ Y}
  (d : Motion K → Direction i) (P : LiftedLine d M) (Q : LiftedLine d N)

def ReadsClasses (v : Ten → K × K) (f s : Bin K)
    (x : Motion K → C.group) (y : Motion K → B.group) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ a : Slice K τ →ₗ[K] K,
    ∀ (R : C.rows) (T : B.rows) (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
      ∃ W, reduceMarks PowerSeries.constantCoeff (Germ.marksOf W) = v ∧
        SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp ∧
        (∀ w, fastTest W q w ↔ x w = C.cls R) ∧ (∀ w, slowTest W p w ↔ y w = B.cls T) ∧
        ∀ c : K, ∃! z : Slice K τ, a z = c ∧ fastTest W q z.val ∧ slowTest W p z.val

theorem read_classes (h : Joint C B v f s d P Q) :
    ReadsClasses C B v f s (familyClass d P C) (familyClass d Q B) := by
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  obtain ⟨_,_,e,⟨gx,ly,sel⟩,_⟩ := h
  intro τ
  obtain ⟨a,D,k,S,_,m,r⟩ := sel τ
  refine ⟨a,fun R T q p hq hp => ?_⟩
  obtain ⟨u,g⟩ := r R T
  obtain ⟨W,⟨o,t,w⟩,_⟩ := g q p hq hp
  have x (z : Motion K) : fastTest W q z ↔ familyClass d P C z = C.cls R := by
    rw [(detect m o hq hp z).1,← gx,e.1.injective.eq_iff]
  have y (z : Motion K) : slowTest W p z ↔ familyClass d Q B z = B.cls T := by
    rw [(detect m o hq hp z).2,← ly,e.2.injective.eq_iff]
  refine ⟨W,o.2.1.1,t,w,x,y,fun c => ?_⟩
  simp only [x,y]
  exact u c

end
end EPI.Incidence.Coble.SmoothingWithArcs
