import EPIActualTwoBoundaryMaps
import EPIMarkedBoundaryCoordinates
import EPIPaperICentralComparison

/-! Paper I, simultaneous smoothing and the prescribed arc. We use one
strict surface, one identification of each H¹, and all four-point frames.
The target spaces here are on the surface, before restriction to the curves. -/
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


def Framed {X : Scheme.{u}} (v : Ten → K × K) (f s : Bin K)
    (u : X ⟶ Plane K) : Prop :=
  let _ : (Plane K).Over (Spec (CommRingCat.of K)) := ⟨ground K⟩
  let _ : X.Over (Spec (CommRingCat.of K)) := ⟨u ≫ ground K⟩
  ∃ (x : LocalData K →ₗ[K] H v fast u) (y : LocalData K →ₗ[K] H v slow u)
    (g : H v fast u ≃ₗ[K] Coker v fast) (h : H v slow u ≃ₗ[K] Coker v slow),
    FromBoundary v fast (fat v fast) (twist K fast.1.toNat) x ∧
    FromBoundary v slow (fat v slow) (twist K slow.1.toNat) y ∧
    (∀ z, g (x z) = obstruction v fast z) ∧
    (∀ z, h (y z) = obstruction v slow z) ∧
    SplitOnMotion v f s x y ∧
    ∀ τ : Fin 4 ↪ Ten,
      (∃ e : Slice K τ ≃ₗ[K] K × H v fast u × H v slow u,
        ∀ z, (e z).2 = simultaneous f s x y z.val) ∧
      ∃ (C : Germ.Chart) (k : Ten × Fin 2) (S : Columns K),
        C.four = τ ∧ Adapted v f s C k S ∧
        ∀ (q p : ℕ) (hq : 0 < q) (hp : 0 < p) (F : H v fast u) (G : H v slow u),
          ∃! W, ContactOrders v f s C k S q p (g F) (h G) W ∧
            SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp

def OnStrict (v : Ten → K × K) (f s : Bin K) : Prop :=
  ordinary v (fun u => both (ground K) (marks v) v (twist K) u ∧ Framed v f s u)

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}

theorem framed_on [CharZero K] (h : LocalModel e v f s P Z) : OnStrict v f s := by
  obtain ⟨_,_,_,a,b,t⟩ := on_smoothing h
  have hp := h.rigid.1.marks.inj (sites_injective e)
  refine (simultaneous_boundary hp h.onto a b).mono (R := fun u =>
    both (ground _) (EPI.ActualNormalConnecting.marks v) v (twist _) u ∧ Framed v f s u) ?_
  intro X u z
  let _ : (Plane (Geometric K)).Over (Spec (CommRingCat.of (Geometric K))) := ⟨ground _⟩
  let _ : X.Over (Spec (CommRingCat.of (Geometric K))) := ⟨u ≫ ground _⟩
  obtain ⟨w,x,y,g,l,hx,hy,gx,ly,o⟩ := z
  refine ⟨w,x,y,g,l,hx,hy,gx,ly,o,fun τ => ?_⟩
  obtain ⟨C,k,S,r,hS,arc⟩ := t τ
  exact ⟨frame_coordinates τ (h.slice τ) (h.dimensions τ).2 g l gx ly,
    C,k,S,r,hS,fun q p hq hp F G => arc q p hq hp (g F) (l G)⟩

theorem geometric_boundary_arcs [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P Z, ∃ h : LocalModel e v f s P Z, OnStrict v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual := by
  obtain ⟨v,f,s,P,Z,h⟩ := geometric_model e
  exact ⟨v,f,s,P,Z,h,framed_on h,central_on h⟩

theorem complex_boundary_arcs :
    ∃ v f s P Z, ∃ h : LocalModel (Marked.embed ℂ) v f s P Z, OnStrict v f s ∧
      CentralComparison h.fast_smooth.actual h.smooth.actual :=
  geometric_boundary_arcs _

end
end EPI.Incidence.Coble.SmoothingWithArcs
