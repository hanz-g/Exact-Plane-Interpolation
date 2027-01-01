import EPIPaperIFiniteTopRestriction
import EPIPaperIArcLinkedRank

/-! The two relative nullities of the predecessor layers, one
bound on the slow layer, and one rank on the surviving fast
subspace suffice. All dimensions except the conclusion concern
finite vector spaces on the single special configuration. -/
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

open LinearMap
variable {A B T : Div} {ef es ts : ℤ}

def FastRank (v : Ten → K × K) (T : Div) (f s : R K)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) (ef : ℤ) : Prop :=
  let φ := (restrictTo v f T).domRestrict (V.comap (restrictTo v s T))
  min (finrank K (range φ) : ℤ) ef ≤ finrank K (range (U.mkQ.comp φ))

theorem residual_rank
    (X : Actual v A f) (Y : Actual v B s) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    (U : Submodule K (Coord f)) (V : Submodule K (Coord s)) [FiniteDimensional K V]
    (hV : (finrank K V : ℤ) ≤ ts-es) (hR : FastRank v T f s U V ef) :
    (finrank K (both v T f s U V) : ℤ) ≤
      max (finrank K (sections v (T-A)) : ℤ)
        ((finrank K (sections v (T-B)) : ℤ) + ts - (ef+es)) := by
  let L : both v T f s U V →ₗ[K] sections v T := (both v T f s U V).subtype
  have u : Function.Injective L := (both v T f s U V).subtype_injective
  have h := EPI.Tail.linked_bound (K := K) (X := ↥(both v T f s U V))
    (V := ↥(sections v T)) L (restrictTo v f T)
    (restrictTo v s T) U V u
    (fun g : both v T f s U V => g.property.1) (fun g : both v T f s U V => g.property.2) hV hR
  rwa [kernel_dimension X ta,kernel_dimension Y tb] at h

theorem finite_linked (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : finrank K (highRows D b x q (q*a-1)) = finrank K (testRows D b x y q p a c (q*a-1)))
    (S : finrank K (highRows D b y p (p*c-1)) = finrank K (testRows D b y x p q c a (p*c-1)))
    (t : D - (a • A + c • B) = T) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    (hV : (finrank K (testRows D b y x p q c a (p*c)) : ℤ) ≤
       finrank K (highRows D b y p (p*c)) + (ts-es))
    (hR : FastRank v T (fibre K x) (fibre K y)
      (topImages D b x y p a c hq) (topImages D b y x q c a hp) ef)
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    (increment D b w : ℤ) ≤
      max (finrank K (sections v (T-A)) : ℤ)
        ((finrank K (sections v (T-B)) : ℤ) + ts - (ef+es)) := by
  subst T
  obtain ⟨l,u⟩ := two_kernels d v₀ X Y cop hq hp ha hc F S wf ws
  have := top_finite D b Y.nz cop.symm q c a hp
  have k := top_bound D b Y.nz cop.symm q c a hp
  exact ⟨l,(Int.ofNat_le.mpr u).trans (residual_rank X Y ta tb _ _ (by omega) hR)⟩

end
end EPI.Incidence.Coble.TwoWeights
