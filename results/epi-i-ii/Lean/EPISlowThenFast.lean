import EPICentralLinkedInequality

/-! Paper I, Proposition 3.2. Choose the slow row first and test the fast row only on a subspace of the actual residual image. -/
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
variable {ef es ts : ℤ}
open LinearMap

def SlowChoice (Y : Actual v slow s) (D : Div) (f : Bin K) (q p a c : ℕ) (ts es : ℤ) : Prop :=
  ∃ l : TestRow slow → K, finrank K (space Y D f l p q c a (c-1)) = 0 ∧
    (finrank K (space Y D f l p q c a c) : ℤ) ≤ ts - es

def FastChoice (X : Actual v fast f) (D T : Div) (s : Bin K) (q p a c : ℕ) (ef : ℤ) : Prop :=
  ∀ H₀ : Submodule K (Coord f), H₀ ≤ range (restrictTo v f T) →
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      min (finrank K H₀ : ℤ) ef ≤ finrank K (H₀.map (output X D s u q p a c).mkQ)

theorem choose_fast (L : Submodule K (Coord s)) (h : FastChoice X D T s q p a c ef) :
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      FastRank v T f s (output X D s u q p a c) L ef := by
  let φ := (restrictTo v f T).domRestrict (L.comap (restrictTo v s T))
  have sub : range φ ≤ range (restrictTo v f T) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  obtain ⟨r,d,g⟩ := h (range φ) sub
  rw [← LinearMap.range_comp] at g
  exact ⟨r,d,g⟩

theorem slow_first [Infinite K] (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (e : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (slowTest : SlowChoice Y D f q p a c ts es)
    (fastTest : FastChoice X D T s q p a c ef) :
    ∃ (l : TestRow slow → K) (u : TestRow fast → K),
      (planeCount D v f s u l q p a c : ℤ) ≤ Target v T ef es ts := by
  obtain ⟨l,ds,top⟩ := slowTest
  obtain ⟨u,df,r⟩ := choose_fast X D (output Y D f l p q c a) fastTest
  exact ⟨l,u,central_target X Y D u l t pr sep hq hp ha hc e ta tb df ds top r⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
