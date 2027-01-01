import EPIEllipticTransportPeriods
import EPIPaperISlowSampleRank

/-! Finite descent in one degree on the actual transverse member. No injectivity of the branch or vanishing of Fourier rows is required as input. -/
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
open EPI.Mixed Filter Topology


variable {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}


variable [CharZero K]
open EPI.Elliptic PowerSeries
open scoped LaurentSeries
variable {D : Div} {A : Powers} {z : ℚ} {q : PowerSeries K} {n o : ℕ}
    {l : ℕ → ℤ} {t : TestRow slow → Geometric K} {τ : Torus K D}

def TaylorComparison (h : LocalModel e v f s P Z) (A : Powers) (z : ℚ)
    (t : TestRow slow → Geometric K) (τ : Torus K D) (q : PowerSeries K) (n : ℕ) : Prop :=
  ∃ c : BaseParameter K q (degreeCover D n), letI := c.φ.toAlgebra
    ∃ ρ : Coord s →ₐ[Geometric K] PowerSeries (ClosureSeries K),
      AtPoint ρ P ∧ SimpleZero (ρ (res s f)) ∧
      SampleLift (SlowSection h.smooth.actual D A z f t n) ρ (c.pull τ) A z (A.b.toNat-n)

theorem TaylorComparison.bound {h : LocalModel e v f s P Z}
    (g : TaylorComparison h A z t τ q n) (d : 0 ≤ D.1) (a : SlowData D A z)
    (r : n+o=A.b.toNat)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n) :
    ∃ σ : Torus K D, finrank (Geometric K) (SlowSection h.smooth.actual D A z f t n) ≤
      finrank (LaurentSeries K) (σ.space A z n o) := by
  obtain ⟨c,g⟩ := g
  let := c.φ.toAlgebra
  obtain ⟨ρ,jp,v,w⟩ := g
  have i := branch_of_first h.slow_prime ρ v.1 v.2
  rw [show A.b.toNat-n = o by omega] at w
  have inj := h.rigid.1.marks.inj (sites_injective e)
  exact ⟨c.pull τ,w.bound (w:=t) (Y:=h.smooth.actual) inj i jp h.single.cross.1
    v d a.contact r b p le_rfl⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
