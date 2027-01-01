import EPIPaperISimultaneousFamily
import EPISurfaceComparison

/-! Prescribe both conormal classes by checking only central equations in
the two marked twists, without an assumption on which sections extend. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u w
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

open Hartogs
variable {Y : Scheme.{u}} {i : X ⟶ Y} [IsClosedImmersion i] {ι : Type w}
  {q : ι → Γ(Y,⊤)} (t : ι → Motion K →ₗ[K] K)
  (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range q)))
  (d : Motion K → Direction i) [∀ z, IsClosedImmersion (d z).j]
  (ev : ∀ z, (d z).Evaluates q t z) (P : LiftedLine d M) (Q : LiftedLine d N)

include gen ev in
theorem prescribe_marked (e : Function.Injective v)
    (fast_eq : ∀ w, Reads (N:=(P.N w).obj) e w (d w).j
      (((Scheme.Modules.pullback (d w).j).obj (P.N w).obj).unitHomEquivTop
        (C.equationArrow ≫ (P.onSlice w).hom)) fast f)
    (slow_eq : ∀ w, Reads (N:=(Q.N w).obj) e w (d w).j
      (((Scheme.Modules.pullback (d w).j).obj (Q.N w).obj).unitHomEquivTop
        (B.equationArrow ≫ (Q.onSlice w).hom)) slow s) :
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    ∀ (x : LocalData K →ₗ[K] C.group) (y : LocalData K →ₗ[K] B.group),
    Directions v f s x y →
    ∃! e : (C.group ≃ₗ[K] Coker v fast) × (B.group ≃ₗ[K] Coker v slow),
      (∀ w, e.1 (familyClass d P C w) = differential v fast f w) ∧
      (∀ w, e.2 (familyClass d Q B w) = differential v slow s w) ∧
      Prescribes C B v f s (familyClass d P C) (familyClass d Q B) e.1 e.2 :=
  prescribe_family C B t gen d ev P Q
    (fun w h => reads_lift (fast_eq w) h) (fun w h => reads_lift (slow_eq w) h)

end
end EPI.Incidence.Coble.SmoothingWithArcs
