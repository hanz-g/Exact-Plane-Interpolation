import EPIPaperICokerInvariance
import EPIPaperIIncidenceMargin

/-! Generic dimension is bounded by a matrix test over the initial
field. Both jet rows may be chosen freely, even if an obstruction
class vanishes. The same arc realizes the two classes. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2) (z : TestRow A → K)

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}

theorem of_jets (Z : TwoCharts v W q p)
    (hx : ∀ i, (PowerSeries.X : PowerSeries K)^q ∣ jetRows fast (marksOf W) (fstEq W) i)
    (hy : ∀ i, (PowerSeries.X : PowerSeries K)^p ∣ jetRows slow (marksOf W) (sndEq W) i)
    (z : TestRow fast → K) (w : TestRow slow → K)
    (ez : leadingClass v fast q (marksOf W) (fstEq W) = classOfRow v fast z)
    (ew : leadingClass v slow p (marksOf W) (sndEq W) = classOfRow v slow w)
    (D : Div) (a c : ℕ) :
    Z.nullity D a c = nullity Z.U.curve Z.V.curve D (remainder D a c) z w q p a c := by
  refine Eq.trans ?_ (invariance Z.U.curve Z.V.curve D (remainder D a c) q p a c
    (z := PowerSeries.coeff q ∘ jetRows fast (marksOf W) (fstEq W))
    (w := PowerSeries.coeff p ∘ jetRows slow (marksOf W) (sndEq W)) ez ew)
  change count v (remainder D a c) (fibre K (fastOf W)) (fibre K (slowOf W)) a c
    (Z.U.cut D (slowOf W) p a c a) (Z.V.cut D (fastOf W) q c a c) = _
  exact congrArg₂ (count v (remainder D a c) (fibre K (fastOf W)) (fibre K (slowOf W)) a c)
    (cut_eq (A := fast) (b := marksOf W) (q := q) (fstEq W) hx Z.U D (slowOf W) p a c a)
    (cut_eq (A := slow) (b := marksOf W) (q := p) (sndEq W) hy Z.V D (fastOf W) q c a c)

theorem recover_count (t : Adapted v f s H k M)
    (o : ContactOrders v f s H k M q p F G W)
    (Z : TwoCharts v W q p)
    (X : Actual v fast f) (Y : Actual v slow s)
    (z : TestRow fast → K) (w : TestRow slow → K)
    (ez : classOfRow v fast z = F) (ew : classOfRow v slow w = G)
    (D : Div) (a c : ℕ) :
    Z.nullity D a c = nullity X Y D (remainder D a c) z w q p a c := by
  obtain ⟨rfl,rfl,hx,hy⟩ := specialize_equations t o
  exact of_jets Z hx hy z w (o.2.2.2.2.1.trans ez.symm) (o.2.2.2.2.2.trans ew.symm) D a c

variable [Infinite K]

theorem central_bound (t : Adapted v f s H k M)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (z : TestRow fast → K) (w : TestRow slow → K)
    (hq : 0 < q) (hp : 0 < p)
    {D : Div} (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤
      nullity X Y D (remainder D a c) z w q p a c := by
  obtain ⟨W,o,_⟩ := t.two_orders hq hp (classOfRow v fast z) (classOfRow v slow w)
  obtain ⟨Z⟩ := arc_charts t o X Y pr sep hq hp
  rw [← recover_count t o Z X Y z w rfl rfl]
  exact (Z.test hq hp d ha hc).1

theorem central_exact (t : Adapted v f s H k M)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (z : TestRow fast → K) (w : TestRow slow → K)
    (hq : 0 < q) (hp : 0 < p)
    {D : Div} (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c)
    (h : nullity X Y D (remainder D a c) z w q p a c ≤ (euler D).toNat) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
      PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have e := (central_bound t X Y pr sep z w hq hp d ha hc).trans h
  exact upper_exact d (by omega)

end CentralJets

end
end EPI.Incidence.Coble.TwoWeights
