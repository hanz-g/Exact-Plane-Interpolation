import EPIPaperIIncidenceOnSmoothing
import EPIPaperICentralIncidenceBound
import EPIPaperISequenceCone

/-! §§2, 3 and 9. Use one geometric model for every ordering, order
vector, degree and pair of jets. No arc is an input to the test. -/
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

def planeData (m : TenOrders) (d : ℕ) : Div := (d,fun i => m i)

def centralCount {v : Ten → K × K} {f s : Bin K}
    (X : Actual v fast f) (Y : Actual v slow s)
    (m : TenOrders) (d : ℕ) (σ : Equiv.Perm Ten)
    (z : TestRow fast → K) (w : TestRow slow → K) (q p a c : ℕ) : ℕ :=
  let D := planeData (m ∘ σ) d
  nullity X Y D (TwoWeights.remainder D a c) z w q p a c

def CentralComparison {v : Ten → K × K} {f s : Bin K}
    (X : Actual v fast f) (Y : Actual v slow s) : Prop :=
  ∀ (m : TenOrders) (d : ℕ) (σ : Equiv.Perm Ten)
    (z : TestRow fast → K) (w : TestRow slow → K)
    (q p a c : ℕ), 0 < q → 0 < p → 0 < a → 0 < c →
    genericDim m (d+1) ≤ centralCount X Y m d σ z w q p a c

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}

theorem central_on (h : LocalModel e v f s P Z) :
    CentralComparison h.fast_smooth.actual h.smooth.actual := by
  obtain ⟨_,_,_,_,t⟩ := h.charts (Fin.castLEEmb (by decide : 4 ≤ 10))
  intro m d σ z w q p a c hq hp ha hc
  let D := planeData (m ∘ σ) d
  have g := central_bound t h.fast_smooth.actual h.smooth.actual h.fast_prime h.separate.1
    z w hq hp (show 0 ≤ D.1 from Int.natCast_nonneg d) ha hc
  have b : ordersOf D = m ∘ σ := by funext i; simp [ordersOf,D,planeData]
  have k : D.1.toNat = d := Int.toNat_natCast _
  rw [b,k,genericDim_rename] at g
  exact g

theorem one_central_pair [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P Z, ∃ _ : LocalModel e v f s P Z,
      ∃ (X : Actual v fast f) (Y : Actual v slow s), CentralComparison X Y := by
  obtain ⟨v,f,s,P,Z,h⟩ := geometric_model e
  exact ⟨v,f,s,P,Z,h,_,_,central_on h⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
