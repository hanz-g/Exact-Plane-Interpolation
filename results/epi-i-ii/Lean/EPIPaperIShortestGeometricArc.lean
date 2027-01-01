import EPIPaperISmoothingWithArcs
import EPIPaperIContactRankTests
import EPIPaperIShortContactProfiles

/-! The least denominators can be chosen prior to both obstruction
classes. All tests take place on one and the same formal arc. -/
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

def AtOrders (v : Ten → K × K) (f s : Bin K)
    (a c : ℕ) {q p : ℕ} (hq : 0 < q) (hp : 0 < p) : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (H : Germ.Chart) (k : Ten × Fin 2) (M : Columns K),
    H.four = τ ∧ Adapted v f s H k M ∧
    ∀ (F : Coker v fast) (G : Coker v slow),
      ∃! W, ContactOrders v f s H k M q p F G W ∧
        SpecializesAll v (Germ.marksOf W) ∧ LinkedAll v f s W hq hp ∧
        ∀ (D T : Div) (ef es ts : ℤ), 0 ≤ D.1 → D - (a • fast + c • slow) = T →
          fast.1 ≤ T.1 → slow.1 ≤ T.1 → RowTests D T v W a c hq hp ef es ts →
          genericDim (ordersOf D) (D.1.toNat+1) ≤
            increment D (Germ.marksOf W) (max (q*a) (p*c)-1) ∧
          (increment D (Germ.marksOf W) (max (q*a) (p*c)-1) : ℤ) ≤ Target v T ef es ts

variable {e : FieldOfDefinition →+* K}
  {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
  {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
  {q p a c : ℕ}

theorem at_orders (h : LocalModel e v f s P Z)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c) :
    AtOrders v f s a c hq hp := by
  intro τ
  obtain ⟨H,k,M,hH,m,j⟩ := (on_smoothing h).2.2.2.2.2 τ
  refine ⟨H,k,M,hH,m,fun F G => ?_⟩
  obtain ⟨W,⟨o,y,u⟩,uniq⟩ := j q p hq hp F G
  refine ⟨W,⟨o,y,u,?_⟩,fun W' l => uniq W' ⟨l.1,l.2.1,l.2.2.1⟩⟩
  intro D T ef es ts d t ta tb k
  exact finite_on_arc m o h.fast_smooth.actual h.smooth.actual h.fast_prime h.separate.1
    hq hp d ha hc t ta tb k (by omega)

theorem shortest (h : LocalModel e v f s P Z)
    (cop : p.Coprime q) (big : c < q) (ha : 0 < a) (hc : 0 < c) (top : p*c < a*q) :
    ∃ (u w : ℕ) (hu : 0 < u) (hw : 0 < w),
      u.Coprime w ∧ c < w ∧ w ≤ 2*c ∧
      (∀ i j, Inside (fun r => p*r/q) c i j → w ≤ j) ∧
      max (w*a) (u*c) ≤ 2*c*a ∧
      (∀ i, order q p a c i = order w u a c i) ∧
      (∀ j, order p q c a j = order u w c a j) ∧
      AtOrders v f s a c hw hu := by
  obtain ⟨u,w,hu,r,l,t,m,_,z,i,j⟩ := shortened cop big hc top
  have hw : 0 < w := by omega
  exact ⟨u,w,hu,hw,r,l,t,m,z,i,j,at_orders h hw hu ha hc⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
