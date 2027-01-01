import EPIPaperIJointRestrictionRank

/-! The whole calculation on T can be replaced by the rank of a
single map out of H⁰(T). Neither curve target needs a dimension
hypothesis. -/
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


open Cusp
variable {T : Div} {ef es : ℤ}
variable (F : DivisorAtlas D b x y q p a c) (S : DivisorAtlas D b y x p q c a)

theorem joint_bound (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v fast (fibre K x)) (Y : Actual v slow (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    [FiniteDimensional K (F.C.space (a-1))] [FiniteDimensional K (S.C.space (c-1))]
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    finrank K (LinearMap.range (tracePair v (remainder D a c)
      (fibre K x) (fibre K y) (F.image hq) (S.image hp))) + increment D b w ≤
      finrank K (sections v (remainder D a c)) + (finrank K (F.C.space (a-1)) + finrank K (S.C.space (c-1))) := by
  obtain ⟨l,u⟩ := two_curves_defect F S d v₀ X Y cop hq hp ha hc
    (T := remainder D a c) rfl wf ws
  refine ⟨l,?_⟩
  rw [← joint_dimension v (remainder D a c) (fibre K x) (fibre K y) (F.image hq) (S.image hp),
    Nat.add_assoc]
  exact Nat.add_le_add_left u _

theorem joint_exact (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v fast (fibre K x)) (Y : Actual v slow (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (f : F.C.space (a-1) = ⊥) (s : S.C.space (c-1) = ⊥)
    (h : (finrank K (sections v (remainder D a c)) : ℤ) ≤
      finrank K (LinearMap.range (tracePair v (remainder D a c)
      (fibre K x) (fibre K y) (F.image hq) (S.image hp))) + max 0 (euler D)) :
    genericDim (ordersOf D) (D.1.toNat+1) = tri (D.1.toNat+1) - jetLength (ordersOf D) ∧
    PrimeTest (ordersOf D) (D.1.toNat+1) := by
  have n : max (q*a) (p*c) ≤ max (q*a) (p*c)-1+1 := by omega
  obtain ⟨l,u⟩ := two_curves F S d v₀ X Y cop hq hp ha hc f s
    ((max_le_iff.mp n).1) ((max_le_iff.mp n).2)
  have r := joint_dimension v (remainder D a c) (fibre K x) (fibre K y) (F.image hq) (S.image hp)
  apply upper_exact d
  apply (Int.ofNat_le.mpr (l.trans u)).trans
  change (finrank K (both v (remainder D a c) _ _ (F.image hq) (S.image hp)) : ℤ) ≤ _
  omega

end
end EPI.Incidence.Coble.TwoWeights
