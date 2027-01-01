import EPIPaperINormalDirections
import EPIActualNormalSystem

/-! Joint normal directions on genuine effective Cartier divisors of
the same strict Rees surface. Both classes are read by restriction on
the same two chosen sections, for all orders, including zero classes. -/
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

def NormalPair {X : Scheme.{u}} (v : Ten → K × K) (f s : Bin K) (u : X ⟶ Plane K) : Prop :=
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
    Directions v f s (C.read.toLinearMap.comp x) (B.read.toLinearMap.comp y)

def NormalModel (v : Ten → K × K) (f s : Bin K) : Prop :=
  EPI.ActualNormalConnecting.ordinary v (fun {X} u => IsIntegral X ∧ Acyclic X ∧
    both (ground K) (EPI.ActualNormalConnecting.marks v) v (twist K) u ∧
    Higher (EPI.ActualNormalConnecting.marks v) u ∧ NormalPair v f s u)

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}

theorem normal_on [CharZero K] (h : LocalModel e v f s P Z) : NormalModel v f s := by
  let L := Geometric K
  let _ : IsIntegral (Plane L) := actual_native_standard_projective_plane_integral (k := L)
  have proper : IsProper (ground L) :=
    EPI.ActualPolynomialPlaneStructure.actual_polynomial_plane_proper L
  have w₀ := framed_on h
  unfold OnStrict EPI.ActualNormalConnecting.ordinary at w₀
  have q := w₀.higher proper
  unfold NormalModel EPI.ActualNormalConnecting.ordinary
  refine q.mono (R := fun {X} u => IsIntegral X ∧ Acyclic X ∧
    both (ground L) (EPI.ActualNormalConnecting.marks v) v (twist L) u ∧
    Higher (EPI.ActualNormalConnecting.marks v) u ∧ NormalPair v f s u) ?_
  intro X u t
  obtain ⟨⟨w,t⟩,r⟩ := t
  refine ⟨r.1,acyclic w r,w,r,?_⟩
  let _ := overStrict u
  let _ : (Plane L).Over (Spec (CommRingCat.of L)) := ⟨ground L⟩
  obtain ⟨C,a,fa⟩ := realize w r h.fast_smooth.actual h.rigid.2.1
  obtain ⟨B,b,sb⟩ := realize w r h.smooth.actual h.rigid.2.2.1
  obtain ⟨x,y,g,l,hx,hy,gx,ly,_⟩ := t
  let _ := overClosed L C.ideal
  let _ := overClosed L B.ideal
  exact ⟨C,B,a,b,x,y,fa,sb,hx,hy,directions_transport h g l gx ly C.read B.read⟩

theorem geometric_normal_arcs [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P Z, ∃ h : LocalModel e v f s P Z, NormalModel v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual := by
  obtain ⟨v,f,s,P,Z,h⟩ := geometric_model e
  exact ⟨v,f,s,P,Z,h,normal_on h,central_on h⟩

theorem complex_normal_arcs :
    ∃ v f s P Z, ∃ h : LocalModel (Marked.embed ℂ) v f s P Z, NormalModel v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual :=
  geometric_normal_arcs _

end
end EPI.Incidence.Coble.SmoothingWithArcs
