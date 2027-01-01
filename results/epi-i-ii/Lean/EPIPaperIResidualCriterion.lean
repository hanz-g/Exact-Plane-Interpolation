import EPIPaperIRestrictionOnOrdinarySurface
import EPIPaperILinkedEulerSplit
import EPIPaperIContactRankTests

/-! I, Proposition 3.2 on a single arc with prescribed normal classes.
The split parameter can be any integer for which the two estimates
hold. The paper takes it to be the staircase area floorCost. -/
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


open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp
variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}
  {T : Div} {j : ℤ}

structure ResidualTest (D T : Div) (v : Ten → K × K) : Prop where
  ta : fast.1 ≤ T.1
  tb : slow.1 ≤ T.1
  hs : pair T slow ≤ euler T - euler D
  hf : euler T - euler D ≤ pair T fast - 1
  rf : (finrank K (sections v (T-fast)) : ℤ) ≤ max 0 (euler (T-fast))
  rs : (finrank K (sections v (T-slow)) : ℤ) ≤ max 0 (euler (T-slow))

def floorCost (p q c : ℕ) : ℤ := ∑ i ∈ Finset.range c, ((p*(i+1)/q:ℕ):ℤ)

structure CurveTests (D : Div) (v : Ten → K × K) (W : Variables → PowerSeries K)
    (a c : ℕ) (hq : 0 < q) (hp : 0 < p) (j : ℤ) where
  A : DivisorAtlas.{u,u,u} D (marksOf W) (fastOf W) (slowOf W) q p a c
  B : DivisorAtlas.{u,u,u} D (marksOf W) (slowOf W) (fastOf W) p q c a
  vf : A.C.space (a-1) = ⊥
  vs : B.C.space (c-1) = ⊥
  fd : FiniteDimensional K (B.C.space c)
  dim : (finrank K (B.C.space c) : ℤ) ≤
    pair (remainder D a c) slow - slowLoss D a c j
  rank : FastRank v (remainder D a c) (fibre K (fastOf W)) (fibre K (slowOf W))
    (A.image hq) (B.image hp) (fastLoss D a j)

theorem exact_along (m : Adapted v f s H k M) (o : ContactOrders v f s H k M q p F G W)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c)
    (res : ResidualTest D (remainder D a c) v) (b : CurveTests D v W a c hq hp j) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  obtain ⟨x,y,_⟩ := specialize_equations m o
  let _ := b.fd
  have e := loss_sum D a c j
  refine chart_exact b.A b.B d o.2.1.1 ?_ ?_ ?_ hq hp ha hc b.vf b.vs rfl res.ta res.tb
    b.dim b.rank e (res.hs.trans_eq e) (e.symm.trans_le res.hf) res.rf res.rs
  · rwa [x]
  · rwa [y]
  · rw [x,y]
    exact pr.irreducible.isRelPrime_iff_not_dvd.mpr sep

end
end EPI.Incidence.Coble.TwoWeights
