import EPIPaperIArcLinkedRank

/-! Use the actual two lifted polynomials in the simultaneous formal arc.
Their moving marked-point tests vanish up to precisely the prescribed
orders, with the two chosen leading classes. -/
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

theorem jet_order {z : CoeffCol D → PowerSeries K} {d : ℕ} {u : Fin d → K}
    {N : Complement K D d} {i : CoeffCol D} {r : PowerSeries K}
    (h : Resolved b i (N.map C) r z (powerDirection q u)) (j : TestRow D) :
    (PowerSeries.X : PowerSeries K)^q ∣ jetRows D b z j := by
  rw [h.2,powerDirection,Matrix.mulVec_smul]
  exact ⟨_,rfl⟩

theorem specialize_equations (m : Adapted v f s H k M)
    (o : ContactOrders v f s H k M q p F G W) :
    fibre K (fastOf W) = f ∧ fibre K (slowOf W) = s ∧
      (∀ j, (PowerSeries.X : PowerSeries K)^q ∣ jetRows fast (marksOf W) (fstEq W) j) ∧
      (∀ j, (PowerSeries.X : PowerSeries K)^p ∣ jetRows slow (marksOf W) (sndEq W) j) := by
  obtain ⟨u,z,t,_,_⟩ := o.1
  refine ⟨?_,?_,jet_order t.2.left,jet_order t.2.right⟩
  · change MvPolynomial.map constantCoeff (Seam.unpack (fstEq W)) = f
    rw [unpack_map]
    change fastOf (constantCoeff ∘ W) = f
    rw [t.1,fast_coordinates _ _ (mem_sections.mp m.fast_mem).1]
  · change MvPolynomial.map constantCoeff (Seam.unpack (sndEq W)) = s
    rw [unpack_map]
    change slowOf (constantCoeff ∘ W) = s
    rw [t.1,slow_coordinates _ _ (mem_sections.mp m.slow_mem).1]

/-- These two conditions are separate finite jet tests at the indicated
weights. The mark motion and equations are shared, including in the
split-extension case. -/
def predecessorTests (D : Div) (W : Variables → PowerSeries K) (q p a c : ℕ) : Prop :=
  symbols D (marksOf W) (fastOf W) (slowOf W) q p a c (q*a-1) = ⊥ ∧
  symbols D (marksOf W) (slowOf W) (fastOf W) p q c a (p*c-1) = ⊥

def linkedSpace (D : Div) (v : Ten → K × K) (W : Variables → PowerSeries K)
    (a c : ℕ) (hq : 0 < q) (hp : 0 < p) :=
  both v (D - (a • fast + c • slow)) (fibre K (fastOf W)) (fibre K (slowOf W))
    (topImages D (marksOf W) (fastOf W) (slowOf W) p a c hq)
    (topImages D (marksOf W) (slowOf W) (fastOf W) q c a hp)

theorem on_arc (m : Adapted v f s H k M) (o : ContactOrders v f s H k M q p F G W)
    (X : Actual v fast f) (Y : Actual v slow s) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (d : 0 ≤ D.1) (ha : 0 < a) (hc : 0 < c)
    (hs : predecessorTests D W q p a c) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (linkedSpace D v W a c hq hp) := by
  obtain ⟨x,y,_⟩ := specialize_equations m o
  apply lower d o.2.1.1 _ _ _ hq hp ha hc hs.1 hs.2
  · rwa [x]
  · rwa [y]
  · rw [x,y]
    exact pr.irreducible.isRelPrime_iff_not_dvd.mpr sep

end
end EPI.Incidence.Coble.TwoWeights
