import EPIPaperIMovingTwoLosses
import EPICentralLinkedInequality

/-! The improved two-sided bound on the actual central plane equations. A comparison by inclusions at a general parameter suffices. -/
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

abbrev remaining (v : Ten → K × K) (T : Div) (f s : Bin K) (B : Submodule K (Coord s)) :=
  survives (restrictTo v f T) (restrictTo v s T) B

variable {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
  (L : EPI.MovingZero.Frame K N (Coord f) a)
  {π : ker (L.π 0) →ₗ[K] Polynomial K} {y₀ : K}

def Reached (X : Actual v fast f) (D : Div) (s : Bin K) (q p a c : ℕ)
    (L : EPI.MovingZero.Frame K N (Coord f) a) : Prop :=
  ∀ᶠ r in cofinite, ∃ u : TestRow fast → K,
    output X D s u q p a c ≤ range (L.π r) ∧
    finrank K (space X D s u q p a c (a-1)) ≤ finrank K (ker (L.π r))

theorem moving_plane (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (eq : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    {e : ℕ} (d : e + finrank K (range π) = a)
    (sym : L.SymbolAt π y₀ (finrank K (range π))) (b : ordinaryAt (range π) y₀)
    (ord : let U := remaining v T f s (output Y D f l p q c a)
           min (finrank K U) e ≤ finrank K (U.map (L.jets e)))
    (hit : Reached X D s q p a c L) :
    ∃ u : TestRow fast → K, (planeCount D v f s u l q p a c : ℤ) ≤
      max ((finrank K (sections v (T-fast)) : ℤ) + finrank K (space Y D f l p q c a (c-1)) +
        finrank K (ker π))
        ((finrank K (sections v (T-slow)) : ℤ) + finrank K (space Y D f l p q c a c) +
          finrank K (ker (L.π 0)) - a) := by
  subst T
  let B := output Y D f l p q c a
  have vf : FiniteDimensional K B := (split_central X Y D 0 l t pr sep hq hp ha hc).2.1
  have g := L.linked (restrictTo v f (remainder D a c))
    (restrictTo v s (remainder D a c)) B d sym b ord
  obtain ⟨r,ht,u,i,f0⟩ := (g.and hit).exists
  obtain ⟨_,_,_,sz,m⟩ := split_central X Y D u l t pr sep hq hp ha hc
  rw [kernel_dimension X ta,kernel_dimension Y tb] at ht
  have im : both v (remainder D a c) f s (output X D s u q p a c) B ≤
      matching (restrictTo v f (remainder D a c)) (restrictTo v s (remainder D a c)) B
        (range (L.π r)) := fun _ hx => ⟨i hx.1,hx.2⟩
  have l0 := Submodule.finrank_mono im
  refine ⟨u,?_⟩
  rw [plane_eq D X Y,m]
  unfold B at l0 ht
  omega

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
