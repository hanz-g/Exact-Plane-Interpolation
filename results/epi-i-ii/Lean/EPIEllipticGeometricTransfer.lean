import EPIEllipticActualPeriods

/-! Transfer the two formal jet ranks along an injective expansion of the actual sections. -/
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

variable {A B : Type*} [Field A] [Field B] [Algebra K B]

def Expands (V : Type*) [AddCommGroup V] [Module K V] {I J : Type*}
    (U : (I → B) →ₗ[B] (J → B)) : Prop :=
  ∃ E : (B ⊗[K] V) →ₗ[B] (I → B), Function.Injective E ∧ ∀ x, U (E x) = 0

theorem Expands.bound {V : Type*} [AddCommGroup V] [Module K V] {I J : Type*}
    [Fintype I] {U : (I → B) →ₗ[B] (J → B)} (e : Expands (K:=K) V U) :
    finrank K V ≤ finrank B (LinearMap.ker U) := by
  obtain ⟨E,h,g⟩ := e
  let G := E.codRestrict (LinearMap.ker U) (fun x => LinearMap.mem_ker.mpr (g x))
  have i : Function.Injective G := fun _ _ q => h (congrArg Subtype.val q)
  simpa only [finrank_baseChange] using LinearMap.finrank_le_finrank_of_injective i

def JetExpansion (Y : Actual v slow s) (D : Div) (P : Powers) (z : ℚ) (f : Bin K)
    (c : TateData A D (P.b.toNat-1)) (ρ : PowerSeries A →+* B) : Prop :=
  ∃ t : TestRow slow → K,
    Expands (K:=K) (space Y D f t z.num.toNat z.den P.b.toNat P.a.toNat (P.b.toNat-1))
      (shortTest c P.a z ρ) ∧
    Expands (K:=K) (space Y D f t z.num.toNat z.den P.b.toNat P.a.toNat P.b.toNat)
      (longTest c P.a z ρ)

theorem JetExpansion.slow {c : TateData A D (P.b.toNat-1)} {ρ : PowerSeries A →+* B}
    (e : JetExpansion Y D P z f c ρ) (t : RankPair A B D P z) :
    SlowChoice Y D f z.den z.num.toNat P.a.toNat P.b.toNat
      (pair (residual D P) slow) (slowNeed D P z) := by
  obtain ⟨v,a,b⟩ := e
  obtain ⟨g,h⟩ := t c ρ
  refine ⟨v,Nat.eq_zero_of_le_zero (a.bound.trans_eq g),?_⟩
  rw [← h]
  exact Int.ofNat_le.mpr b.bound

theorem elliptic_of_expansions
    (e : ∀ (q : ℕ → Div) (p : ℕ → Powers) (z : ℕ → ℚ) (m : ℕ → ℝ),
      Along atTop q m EPI.Tail.r (fun _ => 1) →
      Tendsto (fun i => (p i).b / m i) atTop (𝓝 EPI.Tail.β) →
      ∀ᶠ i in atTop, SlowData (q i) (p i) (z i) →
        ∃ (c : TateData A (q i) ((p i).b.toNat-1)) (ρ : PowerSeries A →+* B),
          JetExpansion Y (q i) (p i) (z i) f c ρ) :
    EllipticEstimate Y f := by
  intro q p z m h t
  filter_upwards [e q p z m h t,formal_five_one (K:=A) (S:=B) (z:=z) h t] with i a r
  intro g
  obtain ⟨_,_,j⟩ := a g
  exact j.slow (r g)

end
end EPI.Incidence.Coble.SmoothingWithArcs
