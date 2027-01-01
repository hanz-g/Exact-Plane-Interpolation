import EPIUniversalCentralRows
import EPIPaperIPlaneAttainment

/-! The successful tests of the linked plane matrix can all be made
with a fixed pair. This applies to arbitrary relabellings. -/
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

open TangentBase (ConormalPair conormal_pair)

open Germ
variable {v : Ten → K × K} {f s : Bin K}
  {D T : Div} {a c q p : ℕ} {es ef ts : ℤ}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}
open Filter Topology

variable {u : TestRow fast → K} {l : TestRow slow → K}

def attainsAt (X : Actual v fast f) (Y : Actual v slow s)
    (u : TestRow fast → K) (l : TestRow slow → K) (m : TenOrders) (d : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm Ten) (q p a c : ℕ), 0 < q ∧ 0 < p ∧ 0 < a ∧ 0 < c ∧
    centralCount X Y m d σ u l q p a c ≤ tri (d+1) - jetLength m

theorem attains_iff [Infinite K] (h : Optimal v f s u l) :
    attains X Y m d ↔ attainsAt X Y u l m d := by
  constructor
  · rintro ⟨σ,z,w,q,p,a,c,hq,hp,ha,hc,t⟩
    refine ⟨σ,q,p,a,c,hq,hp,ha,hc,le_trans ?_ t⟩
    dsimp only [centralCount]
    rw [← plane_eq _ X Y,← plane_eq _ X Y]
    exact h _ _ _ _ _ _ _
  · rintro ⟨σ,q,p,a,c,hq,hp,ha,hc,t⟩
    exact ⟨σ,u,l,q,p,a,c,hq,hp,ha,hc,t⟩

theorem fixed_attainment [Uncountable K] (X : Actual v fast f) (Y : Actual v slow s) :
    ∃ u l, ∀ m d, attains X Y m d ↔ attainsAt X Y u l m d := by
  obtain ⟨u,l,h⟩ := fixed_rows v f s
  exact ⟨u,l,fun _ _ => attains_iff h⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
