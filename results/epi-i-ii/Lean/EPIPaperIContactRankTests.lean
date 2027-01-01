import EPIPaperIFiniteLinkedComparison
import EPIPaperIConcreteLinkedArcs

/-! Row tests on a prescribed pair of normal classes. All the row
spaces use the very same arc, and the slow trace is imposed before
taking the fast rank. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp
variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}
  {T : Div} {ef es ts : ℤ}

def RowTests (D T : Div) (v : Ten → K × K) (W : Variables → PowerSeries K)
    (a c : ℕ) (hq : 0 < q) (hp : 0 < p) (ef es ts : ℤ) : Prop :=
  let x := fastOf W
  let y := slowOf W
  let b := marksOf W
  finrank K (highRows D b x q (q*a-1)) = finrank K (testRows D b x y q p a c (q*a-1)) ∧
  finrank K (highRows D b y p (p*c-1)) = finrank K (testRows D b y x p q c a (p*c-1)) ∧
  (finrank K (testRows D b y x p q c a (p*c)) : ℤ) ≤
    finrank K (highRows D b y p (p*c)) + (ts-es) ∧
  FastRank v T (fibre K x) (fibre K y)
    (topImages D b x y p a c hq) (topImages D b y x q c a hp) ef

def Target (v : Ten → K × K) (T : Div) (ef es ts : ℤ) :=
  max (finrank K (sections v (T-fast)) : ℤ)
    ((finrank K (sections v (T-slow)) : ℤ) + ts - (ef+es))

theorem finite_on_arc (m : Adapted v f s H k M) (o : ContactOrders v f s H k M q p F G W)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • fast + c • slow) = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (h : RowTests D T v W a c hq hp ef es ts) (n : max (q*a) (p*c) ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D (marksOf W) w ∧
      (increment D (marksOf W) w : ℤ) ≤ Target v T ef es ts := by
  obtain ⟨x,y,_⟩ := specialize_equations m o
  obtain ⟨l,r⟩ := max_le_iff.mp n
  refine finite_linked d o.2.1.1 ?_ ?_ ?_ hq hp ha hc h.1 h.2.1 t ta tb h.2.2.1 h.2.2.2 l r
  · rwa [x]
  · rwa [y]
  · rw [x,y]
    exact pr.irreducible.isRelPrime_iff_not_dvd.mpr sep

end
end EPI.Incidence.Coble.TwoWeights
