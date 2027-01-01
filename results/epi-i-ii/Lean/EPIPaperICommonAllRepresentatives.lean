import EPIPaperICommonCentralDivision

/-! All residual divisors and all representatives of the two leading obstruction classes can use this one arc. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

structure ResidualTests (i : Function.Injective v) (X : Actual v fast f) (Y : Actual v slow s)
    (W : Variables → PowerSeries K) (q p : ℕ) (U : Coker v fast) (V : Coker v slow) : Prop where
  data : ∃ e : Function.Injective (centres (marksOf W)),
    (∀ D, (∃ j : Γ(strict (marksOf W) D,⊤) → Γ(strict (centres (marksOf W)) D,⊤),
      ByRestriction constantCoeff D j ∧ ∀ g, g ∈ specialized e D ↔ ∃ u, j u = g) ∧
      genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (specialized e D)) ∧
    ∀ r l, classOfRow v fast r = U → classOfRow v slow l = V →
    ∀ (D : Div) (a c : ℕ), 0 ≤ D.1 → 0 < a → 0 < c →
    finrank K (space X D s r q p a c (a-1)) = 0 →
    finrank K (space Y D f l p q c a (c-1)) = 0 →
    DividesInto e i D (TwoWeights.remainder D a c) f s a c
      (CentralJets.output X D s r q p a c) (CentralJets.output Y D f l p q c a)

theorem residual_tests [Infinite K] (i : Function.Injective v)
    (X : Actual v fast f) (Y : Actual v slow s) (cop : IsRelPrime f s)
    {hq : 0 < q} {hp : 0 < p}
    (h : ContactOrders v f s H k J q p U V W) (z : LinkedAll v f s W hq hp) :
    ResidualTests i X Y W q p U V := by
  have o : centres (marksOf W) = v := h.2.1.1
  have e : Function.Injective (centres (marksOf W)) := o.symm ▸ i
  refine ⟨e,fun D => ⟨specialized_iff e D,(specialized_dim e D).2⟩,?_⟩
  intro r l hr hl D a c d ha hc F S
  obtain ⟨fx,sy,xt,yt,_⟩ := z
  exact divide_on_arc e i X Y cop o fx sy xt yt
    (h.2.2.2.2.1.trans hr.symm) (h.2.2.2.2.2.trans hl.symm) d hq hp ha hc F S

end
end EPI.Incidence.Coble.TwoWeights.Disk
