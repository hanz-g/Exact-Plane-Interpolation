import EPIPaperIShortestGeometricArc
import EPIPaperIResidualCriterion

/-! On the same simultaneous smoothing, fix the four marks before
the two classes. One arc suffices for every admissible comparison. -/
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

def Comparison (v : Ten → K × K) (f s : Bin K)
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (H : Germ.Chart) (k : Ten × Fin 2) (M : Columns K),
    H.four = τ ∧ Adapted v f s H k M ∧
    ∀ (F : Coker v fast) (G : Coker v slow),
      ∃! W, ContactOrders v f s H k M q p F G W ∧
        SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp ∧
        ∀ (D : Div) (a c : ℕ) (j : ℤ), 0 ≤ D.1 → 0 < a → 0 < c →
          ResidualTest D (remainder D a c) v → Nonempty (CurveTests D v W a c hq hp j) →
          genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
          PrimeTest (ordersOf D) (D.1.toNat+1)

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
  {q p a c : ℕ}

theorem comparison_on (h : LocalModel e v f s P Z)
    (hq : 0 < q) (hp : 0 < p) : Comparison v f s hq hp := by
  intro τ
  obtain ⟨H,k,M,hH,m,r⟩ := (on_smoothing h).2.2.2.2.2 τ
  refine ⟨H,k,M,hH,m,fun F G => ?_⟩
  obtain ⟨W,⟨o,y,u⟩,uniq⟩ := r q p hq hp F G
  refine ⟨W,⟨o,y,u,?_⟩,fun W' l => uniq W' ⟨l.1,l.2.1,l.2.2.1⟩⟩
  rintro D a c j d ha hc res ⟨b⟩
  exact exact_along m o h.fast_smooth.actual h.smooth.actual h.fast_prime h.separate.1
    hq hp d ha hc res b

end
end EPI.Incidence.Coble.SmoothingWithArcs
