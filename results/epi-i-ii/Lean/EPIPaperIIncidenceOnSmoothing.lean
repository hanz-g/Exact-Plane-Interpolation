import EPIPaperIIncidenceOnArc
import EPIPaperIComparisonOnSmoothing

/-! The whole test is a nullity bound for one system of linear
equations. Its two weighted substitutions come from the same arc.
The four marks are fixed before the two directions are prescribed. -/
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

def IncidenceComparison (v : Ten → K × K) (f s : Bin K)
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (H : Germ.Chart) (k : Ten × Fin 2) (M : Columns K),
    H.four = τ ∧ Adapted v f s H k M ∧
    ∀ (F : Coker v fast) (G : Coker v slow),
      ∃! W, ContactOrders v f s H k M q p F G W ∧
        SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp ∧
        ∃ Z : TwoCharts v W q p, ∀ (D : Div) (a c : ℕ), 0 ≤ D.1 → 0 < a → 0 < c →
          genericDim (ordersOf D) (D.1.toNat+1) ≤ Z.nullity D a c ∧
          (Z.nullity D a c ≤ (euler D).toNat →
            genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
            PrimeTest (ordersOf D) (D.1.toNat+1))

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
  {q p a c : ℕ}

theorem incidence_on (h : LocalModel e v f s P Z)
    (hq : 0 < q) (hp : 0 < p) : IncidenceComparison v f s hq hp := by
  intro τ
  obtain ⟨H,k,M,hH,m,r⟩ := (on_smoothing h).2.2.2.2.2 τ
  refine ⟨H,k,M,hH,m,fun F G => ?_⟩
  obtain ⟨W,⟨o,y,u⟩,uniq⟩ := r q p hq hp F G
  refine ⟨W,⟨o,y,u,?_⟩,fun W' l => uniq W' ⟨l.1,l.2.1,l.2.2.1⟩⟩
  obtain ⟨C⟩ := arc_charts m o h.fast_smooth.actual h.smooth.actual h.fast_prime h.separate.1 hq hp
  exact ⟨C,fun _ _ _ d ha hc => C.test hq hp d ha hc⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
