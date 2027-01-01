import EPIPaperIExtensionCoordinates
import EPIPaperIJointNormalArcs

/-! The same marked surface supports all conormal extension classes
and the two independent profiles. The representatives here encode
the marked obstruction through the actual Cartier restriction. -/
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

def ClassifiedPair {X : Scheme.{u}} (v : Ten → K × K) (f s : Bin K) (u : X ⟶ Plane K) : Prop :=
  let _ := overStrict u
  let _ : (Plane K).Over (Spec (CommRingCat.of K)) := ⟨ground K⟩
  ∃ (C : Realized K (strictLine v fast u)) (B : Realized K (strictLine v slow u))
    (a : Γ(strictLine v fast u,⊤) ≃ₗ[K] sections v fast)
    (b : Γ(strictLine v slow u,⊤) ≃ₗ[K] sections v slow)
    (x : LocalData K →ₗ[K] H v fast u) (y : LocalData K →ₗ[K] H v slow u),
    (a C.section₀).val = f ∧ (b B.section₀).val = s ∧
    FromBoundary v fast (fat v fast) (twist K fast.1.toNat) x ∧
    FromBoundary v slow (fat v slow) (twist K slow.1.toNat) y ∧
    let _ := overClosed K C.ideal
    let _ := overClosed K B.ideal
    Directions v f s (C.read.toLinearMap.comp x) (B.read.toLinearMap.comp y) ∧
    Selects C B v f s (C.read.toLinearMap.comp x) (B.read.toLinearMap.comp y)

def ClassifiedModel (v : Ten → K × K) (f s : Bin K) : Prop :=
  EPI.ActualNormalConnecting.ordinary v (fun {X} u => IsIntegral X ∧ Acyclic X ∧
    both (ground K) (EPI.ActualNormalConnecting.marks v) v (twist K) u ∧
    Higher (EPI.ActualNormalConnecting.marks v) u ∧ ClassifiedPair v f s u)

theorem classified_model {v : Ten → K × K} {f s : Bin K}
    (w : NormalModel v f s) : ClassifiedModel v f s := by
  unfold NormalModel EPI.ActualNormalConnecting.ordinary at w
  unfold ClassifiedModel EPI.ActualNormalConnecting.ordinary
  refine w.mono (R := fun {X} u => IsIntegral X ∧ Acyclic X ∧
    both (ground K) (EPI.ActualNormalConnecting.marks v) v (twist K) u ∧
    Higher (EPI.ActualNormalConnecting.marks v) u ∧ ClassifiedPair v f s u) ?_
  intro X u t
  obtain ⟨r,h,j,k,H⟩ := t
  let _ := overStrict u
  let _ : (Plane K).Over (Spec (CommRingCat.of K)) := ⟨ground K⟩
  obtain ⟨C,B,a,b,x,y,ha,hb,hx,hy,g⟩ := H
  let _ := overClosed K C.ideal
  let _ := overClosed K B.ideal
  exact ⟨r,h,j,k,C,B,a,b,x,y,ha,hb,hx,hy,g,
    select_extensions C B (v := v) (f := f) (s := s)
      (C.read.toLinearMap.comp x) (B.read.toLinearMap.comp y) g⟩

theorem geometric_extension_classes [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P Z, ∃ h : LocalModel e v f s P Z, ClassifiedModel v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual := by
  obtain ⟨v,f,s,P,Z,h,t,c⟩ := geometric_normal_arcs e
  exact ⟨v,f,s,P,Z,h,classified_model t,c⟩

theorem complex_extension_classes :
    ∃ v f s P Z, ∃ h : LocalModel (Marked.embed ℂ) v f s P Z, ClassifiedModel v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual :=
  geometric_extension_classes _

end
end EPI.Incidence.Coble.SmoothingWithArcs
