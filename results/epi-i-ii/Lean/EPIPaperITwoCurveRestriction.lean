import EPIPaperIDivisorAtlas

/-! I, §3. The two predecessor spaces and the two top images on the
curves bound the very same residual linear system on the plane.
No matrix-kernel side condition appears in the hypotheses. -/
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


variable {A B T : Div} {ef es ts : ℤ}
variable (F : DivisorAtlas D b x y q p a c) (S : DivisorAtlas D b y x p q c a)

theorem two_curves (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (f : F.C.space (a-1) = ⊥) (s : S.C.space (c-1) = ⊥)
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    increment D b w ≤ finrank K (both v (D - (a • A + c • B)) (fibre K x) (fibre K y)
      (F.image hq) (S.image hp)) := by
  obtain ⟨l,u⟩ := two_kernels d v₀ X Y cop hq hp ha hc
    (F.predecessor X.nz hq ha f) (S.predecessor Y.nz hp hc s) wf ws
  exact ⟨l,u.trans (Submodule.finrank_mono fun _ m =>
    ⟨F.inclusion hq m.1,S.inclusion hp m.2⟩)⟩

theorem chart_bound (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (f : F.C.space (a-1) = ⊥) (s : S.C.space (c-1) = ⊥)
    (t : D - (a • A + c • B) = T) (ta : A.1 ≤ T.1) (tb : B.1 ≤ T.1)
    [FiniteDimensional K (S.C.space c)] (hV : (finrank K (S.C.space c) : ℤ) ≤ ts-es)
    (hR : FastRank v T (fibre K x) (fibre K y) (F.image hq) (S.image hp) ef)
    (wf : q*a ≤ w+1) (ws : p*c ≤ w+1) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ increment D b w ∧
    (increment D b w : ℤ) ≤
      max (finrank K (sections v (T-A)) : ℤ)
        ((finrank K (sections v (T-B)) : ℤ) + ts - (ef+es)) := by
  subst T
  obtain ⟨l,u⟩ := two_curves F S d v₀ X Y cop hq hp ha hc f s wf ws
  obtain ⟨fd,r⟩ := S.size hp cop.symm
  have z : (finrank K (S.image hp) : ℤ) ≤ ts-es := (Int.ofNat_le.mpr r).trans hV
  exact ⟨l,(Int.ofNat_le.mpr u).trans
    (residual_rank X Y ta tb (F.image hq) (S.image hp) z hR)⟩

end
end EPI.Incidence.Coble.TwoWeights
