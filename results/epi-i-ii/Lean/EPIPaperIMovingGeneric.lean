import EPIPaperIMovingPlane

/-! The upper and lower fast rank tests are independent. A loss in one of them changes a single branch of the bound. -/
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
variable {B T : Div} {z z' : TestRow A → K}

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}


variable (X : Actual v fast f) (Y : Actual v slow s) (D : Div)
  (u : TestRow fast → K) (l : TestRow slow → K)
variable {ef es ts : ℤ} [Infinite K]

open EPI.MovingZero Filter LinearMap
open scoped Polynomial

variable {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
  (L : EPI.MovingZero.Frame K N (Coord f) a)
  {π : ker (L.π 0) →ₗ[K] Polynomial K} {y₀ : K}

theorem moving_generic (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (nn : 0 ≤ D.1) (eq : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    {e : ℕ} (d : e + finrank K (range π) = a)
    (sym : L.SymbolAt π y₀ (finrank K (range π))) (b : ordinaryAt (range π) y₀)
    (ord : let U := remaining v T f s (output Y D f l p q c a)
           min (finrank K U) e ≤ finrank K (U.map (L.jets e)))
    (hit : Reached X D s q p a c L) :
    (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤
      max ((finrank K (sections v (T-fast)) : ℤ) + finrank K (space Y D f l p q c a (c-1)) +
        finrank K (ker π))
        ((finrank K (sections v (T-slow)) : ℤ) + finrank K (space Y D f l p q c a c) +
          finrank K (ker (L.π 0)) - a) := by
  obtain ⟨u,h⟩ := moving_plane X Y D l L t pr sep hq hp ha hc eq ta tb d sym b ord hit
  exact (Int.ofNat_le.mpr (plane_bound D X Y u l t pr sep hq hp nn ha hc)).trans h

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
