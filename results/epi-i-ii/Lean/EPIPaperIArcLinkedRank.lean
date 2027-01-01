import EPIPaperILinkedSpecialization

/-! Feed the very same divided section to the linked rank comparison
of I, §§3–4. The slow subspace is imposed before testing the fast one. -/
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
variable {A B : Div}

open LinearMap

theorem kernel_dimension {T : Div} (h : Actual v A f) (d : A.1 ≤ T.1) :
    finrank K (ker (restrictTo v f T)) = finrank K (sections v (T-A)) := by
  have e := h.exact d
  unfold Coble.W at e
  exact Nat.add_left_cancel ((restrictTo v f T).finrank_range_add_finrank_ker.trans e.symm)

/-- The rank and dimension assumptions can be checked on larger
spaces U,V, for instance by separate curve computations. -/
theorem linked_rank {T : Div} (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (F : symbols D b x y q p a c (q*a-1) = ⊥)
    (S : symbols D b y x p q c a (p*c-1) = ⊥)
    (t : D - (a • A + c • B) = T) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    (U : Submodule K (Coord (fibre K x))) (V : Submodule K (Coord (fibre K y)))
    [FiniteDimensional K V]
    (hu : topImages D b x y p a c hq ≤ U) (hv : topImages D b y x q c a hp ≤ V)
    {ef es ts : ℤ} (hV : (finrank K V : ℤ) ≤ ts-es)
    (hR :
      let φ := (restrictTo v (fibre K x) T).domRestrict
        (V.comap (restrictTo v (fibre K y) T))
      min (finrank K (range φ) : ℤ) ef ≤ finrank K (range (U.mkQ.comp φ))) :
    (genericDim (ordersOf D) (D.1.toNat+1) : ℤ) ≤
      max (finrank K (sections v (T-A)) : ℤ)
        ((finrank K (sections v (T-B)) : ℤ) + ts - (ef+es)) := by
  subst T
  obtain ⟨L,u,e⟩ := shared d v₀ X Y cop hq hp ha hc F S
  have t := EPI.Tail.linked_bound L (restrictTo v (fibre K x) _)
    (restrictTo v (fibre K y) _) U V u (fun g => hu (e g).2.1) (fun g => hv (e g).2.2) hV hR
  rw [kernel_dimension X ta,kernel_dimension Y tb] at t
  exact le_trans (Int.ofNat_le.mpr (extending_lower D b)) t

end
end EPI.Incidence.Coble.TwoWeights
