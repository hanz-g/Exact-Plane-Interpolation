import EPICentralSplitDimension
import EPIPlaneSymbolIncidence

/-! Paper I, Proposition 3.2. The stronger inequality with both predecessor losses and the actual fast rank. -/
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

theorem central_cancellation (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (e : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (hR : FastRank v T f s (output X D s u q p a c) (output Y D f l p q c a) ef) :
    (planeCount D v f s u l q p a c : ℤ) ≤
      finrank K (space X D s u q p a c (a-1)) +
        max ((finrank K (sections v (T-fast)) : ℤ) + finrank K (space Y D f l p q c a (c-1)))
          ((finrank K (sections v (T-slow)) : ℤ) + finrank K (space Y D f l p q c a c) - ef) := by
  subst T
  obtain ⟨_,vf,_,sz,g⟩ := split_central X Y D u l t pr sep hq hp ha hc
  have h := residual_rank X Y ta tb _ (output Y D f l p q c a)
    (ts := finrank K (output Y D f l p q c a)) (es:=0) (le_of_eq (sub_zero _).symm) hR
  rw [plane_eq D X Y,g]
  omega

theorem central_target (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (e : remainder D a c = T) (ta : fast.1 ≤ T.1) (tb : slow.1 ≤ T.1)
    (df : finrank K (space X D s u q p a c (a-1)) = 0)
    (ds : finrank K (space Y D f l p q c a (c-1)) = 0)
    (top : (finrank K (space Y D f l p q c a c) : ℤ) ≤ ts - es)
    (hR : FastRank v T f s (output X D s u q p a c) (output Y D f l p q c a) ef) :
    (planeCount D v f s u l q p a c : ℤ) ≤ Target v T ef es ts := by
  have h := central_cancellation X Y D u l t pr sep hq hp ha hc e ta tb hR
  unfold Target
  omega

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
