import EPIPaperISlowBranch

/-! I §5 to §3. Only existence of unshifted expansions of individual sections at one branch is used. -/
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


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type*} [Field S]

open scoped LaurentSeries
variable {k : Type*} [Field k] [CharZero k] {l : ℕ → ℤ}

def BothBranches (k : Type*) [Field k] [CharZero k] (Y : Actual v slow s)
    (D : Div) (P : Powers) (z : ℚ) (f : Bin K) : Prop :=
  ∃ t, BranchAt k Y D P z f t (P.b.toNat-1) ∧ BranchAt k Y D P z f t P.b.toNat

theorem BothBranches.slow (h : BothBranches k Y D P z f)
    (a : SlowData D P z) (r : TorusRanks k D P z) :
    SlowChoice Y D f z.den z.num.toNat P.a.toNat P.b.toNat
      (pair (residual D P) slow) (slowNeed D P z) := by
  obtain ⟨t,e,g⟩ := h
  have v := a.contact.right
  have p := a.profiles
  have w := p.large
  rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ P.b.toNat)] at w
  obtain ⟨x,hx⟩ := e.bound (o:=1) p.small a.contact (by omega) (by omega)
  obtain ⟨y,hy⟩ := g.bound (o:=0) w a.contact (by omega) (by omega)
  refine ⟨t,Nat.eq_zero_of_le_zero (hx.trans_eq (r x).1),?_⟩
  rw [← (r y).2]
  exact Int.ofNat_le.mpr hy

theorem elliptic_of_germs
    (e : ∀ (q : ℕ → Div) (p : ℕ → Powers) (z : ℕ → ℚ) (m : ℕ → ℝ),
      Along atTop q m EPI.Tail.r (fun _ => 1) →
      Tendsto (fun i => (p i).b / m i) atTop (𝓝 EPI.Tail.β) →
      ∀ᶠ i in atTop, SlowData (q i) (p i) (z i) →
        BothBranches k Y (q i) (p i) (z i) f) :
    EllipticEstimate Y f := by
  intro q p z m h t
  filter_upwards [e q p z m h t,torus_five_one (K:=k) (z:=z) h t] with i a r
  intro g
  exact (a g).slow g (r g)

end
end EPI.Incidence.Coble.SmoothingWithArcs
