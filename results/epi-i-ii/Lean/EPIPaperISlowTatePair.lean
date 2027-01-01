import EPIPaperISlowTateDescent

/-! Both degrees use the same marked point, line and original period. Their ramified coordinates need not agree. -/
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

variable {h : LocalModel e v f s P Z}

def Compared (h : LocalModel e v f s P Z) (D : Div) (A : Powers) (z : ℚ) : Prop :=
  ∃ (t : TestRow slow → Geometric K) (τ : Torus K D) (q : PowerSeries K),
    DoubleZero q ∧ TaylorComparison h A z t τ q (A.b.toNat-1) ∧
      TaylorComparison h A z t τ q A.b.toNat

theorem Compared.slow (m : Compared h D A z)
    (d : 0 ≤ D.1) (a : SlowData D A z) (r : TorusRanks K D A z) :
    SlowChoice h.smooth.actual D f z.den z.num.toNat A.a.toNat A.b.toNat
      (pair (residual D A) slow) (slowNeed D A z) := by
  obtain ⟨t,τ,q,_,e,g⟩ := m
  have v := a.contact.right
  have p := a.profiles
  have w := p.large
  rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ A.b.toNat)] at w
  obtain ⟨x,hx⟩ := e.bound (o:=1) d a (by omega) p.small (by omega)
  obtain ⟨y,hy⟩ := g.bound (o:=0) d a (by omega) w (by omega)
  refine ⟨t,Nat.eq_zero_of_le_zero (hx.trans_eq (r x).1),?_⟩
  rw [← (r y).2]
  exact Int.ofNat_le.mpr hy

def Comparisons (h : LocalModel e v f s P Z) : Prop :=
  ∀ (q : ℕ → Div) (p : ℕ → Powers) (z : ℕ → ℚ) (m : ℕ → ℝ),
    Along atTop q m EPI.Tail.r (fun _ => 1) →
    Tendsto (fun i => (p i).b / m i) atTop (𝓝 EPI.Tail.β) →
    ∀ᶠ i in atTop, SlowData (q i) (p i) (z i) → Compared h (q i) (p i) (z i)

theorem elliptic_of_comparisons (e : Comparisons h) :
    EllipticEstimate h.smooth.actual f := by
  intro q p z m d t
  have y : ∀ᶠ i in atTop, 0 ≤ (q i).1 := by
    have l : 0 < EPI.Tail.r := by linarith only [EPI.Tail.root_bounds.1]
    filter_upwards [d.deg.eventually (lt_mem_nhds l),d.grows.eventually (eventually_gt_atTop 0)]
      with i a b
    have u : 0 < ((q i).1:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ b).mp a
    exact (Int.cast_pos.mp u).le
  filter_upwards [e q p z m d t,y,torus_five_one (K:=K) (z:=z) d t] with i a w r
  intro g
  exact (a g).slow w g (r g)

theorem reduction_via_torus [IsAlgClosed K] (L : Type*) [Field L] [CharZero L]
    (sl : Comparisons h) (fa : FastEstimate h.fast_smooth.actual s) : Consequences L :=
  reduction_on_model L h (elliptic_of_comparisons sl) fa

end
end EPI.Incidence.Coble.SmoothingWithArcs
