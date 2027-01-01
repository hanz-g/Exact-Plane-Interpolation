import EPIPaperISectionIncidenceSystem

/-! The specified simultaneous arc supplies the two concrete
arrays and their shift parameters, independently of the divisors
to be tested later. -/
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
variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}

structure TwoCharts (v : Ten → K × K) (W : Variables → PowerSeries K) (q p : ℕ) where
  U : MarkedCharts v (marksOf W) fast (fastOf W) q
  V : MarkedCharts v (marksOf W) slow (slowOf W) p
  regular : IsRelPrime (fibre K (fastOf W)) (fibre K (slowOf W))

theorem arc_charts (m : Adapted v f s H k M)
    (o : ContactOrders v f s H k M q p F G W)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) : Nonempty (TwoCharts v W q p) := by
  obtain ⟨x,y,l,r⟩ := specialize_equations m o
  have t : truncated fast (marksOf W) (q-1) (fastOf W) := by
    refine ⟨fstEq W,rfl,?_⟩
    rwa [Nat.sub_add_cancel hq]
  have t' : truncated slow (marksOf W) (p-1) (slowOf W) := by
    refine ⟨sndEq W,rfl,?_⟩
    rwa [Nat.sub_add_cancel hp]
  obtain ⟨U⟩ := markedCharts_exists hq o.2.1.1 (by rwa [x]) t
  obtain ⟨V⟩ := markedCharts_exists hp o.2.1.1 (by rwa [y]) t'
  exact ⟨⟨U,V,by rw [x,y]; exact pr.irreducible.isRelPrime_iff_not_dvd.mpr sep⟩⟩

def TwoCharts.nullity (Z : TwoCharts v W q p) (D : Div) (a c : ℕ) :=
  finrank K (LinearMap.ker (system Z.U Z.V D (remainder D a c) a c))

theorem TwoCharts.test [Infinite K] (Z : TwoCharts v W q p)
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ Z.nullity D a c ∧
    (Z.nullity D a c ≤ (euler D).toNat →
      genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
      PrimeTest (ordersOf D) (D.1.toNat+1)) :=
  ⟨system_bound Z.U Z.V d Z.regular hq hp ha hc rfl,
    system_exact Z.U Z.V d Z.regular hq hp ha hc rfl⟩

end
end EPI.Incidence.Coble.TwoWeights
