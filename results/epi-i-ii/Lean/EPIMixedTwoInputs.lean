import EPIMixedChangingLabels
import EPIMixedCurveWindows

/-! Separate the two outstanding rank statements from the numerical and geometric hypotheses. -/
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

variable {v : Ten → K × K} {f s : Bin K}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {D : Div} {P : Powers} {z : ℚ}
variable {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}

structure SlowData (D : Div) (P : Powers) (z : ℚ) : Prop where
  contact : Contact P z
  loss : 0 ≤ slowNeed D P z ∧ 2*slowNeed D P z < P.b
  top : 0 ≤ pair (residual D P) slow - slowNeed D P z ∧
      2*(pair (residual D P) slow - slowNeed D P z) < P.b+1

structure FastData (D : Div) (P : Powers) (z : ℚ) : Prop where
  contact : Contact P z
  even : 2 ∣ P.a
  window : Mixed.Window D P z
  loss : 0 ≤ fastNeed D P z ∧ fastNeed D P z ≤ P.a
  top : P.a + 3 ≤ pair (residual D P) fast
  marks : Slots.placed D.2

theorem slow_data (a : Ready v D P z) : SlowData D P z := by
  obtain ⟨b,c,e⟩ := a.slow_rank
  refine ⟨a.contact,?_,?_⟩ <;> unfold slowNeed <;> omega

theorem fast_data (a : Ready v D P z) (w : Mixed.Window D P z) (t : Slots.placed D.2) :
    FastData D P z := by
  obtain ⟨b,c,e⟩ := a.fast_rank
  exact ⟨a.contact,a.even,w,⟨b.le,c.le⟩,by omega,t⟩

def EllipticEstimate (Y : Actual v slow s) (f : Bin K) : Prop :=
  ∀ (D : ℕ → Div) (P : ℕ → Powers) (z : ℕ → ℚ) (m : ℕ → ℝ),
    Along atTop D m EPI.Tail.r (fun _ => 1) →
    Tendsto (fun i => (P i).b / m i) atTop (𝓝 EPI.Tail.β) →
    ∀ᶠ i in atTop, SlowData (D i) (P i) (z i) →
      SlowChoice Y (D i) f (z i).den (z i).num.toNat (P i).a.toNat (P i).b.toNat
        (pair (residual (D i) (P i)) slow) (slowNeed (D i) (P i) (z i))

def FastEstimate (X : Actual v fast f) (s : Bin K) : Prop :=
  ∀ (D : Div) (P : Powers) (z : ℚ), FastData D P z →
    FastChoice X D (residual D P) s z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z)

theorem eventually_both (sl : EllipticEstimate Y f) (fa : FastEstimate X s)
    {D : ℕ → Div} {P : ℕ → Powers} {z : ℕ → ℚ} {m : ℕ → ℝ}
    (g : Along atTop D m EPI.Tail.r (fun _ => 1))
    (h : Mixed.Limits atTop D m P z) (p : ∀ t, Slots.placed (D t).2)
    (a : ∀ᶠ i in atTop, Ready v (D i) (P i) (z i)) :
    ∀ᶠ i in atTop, Ready v (D i) (P i) (z i) ∧ Ranks X Y (D i) (P i) (z i) := by
  filter_upwards [sl D P z m g h.b,h.window,a] with i k w r
  exact ⟨r,k (slow_data r),fa _ _ _ (fast_data r w (p i))⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
