import BiranIIOriginalFiniteTwoStageVeryGeneralSignedOrdinarySingleton
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Actual finite interpolation underlying manuscript q:15 for the
ordinary singleton motion. Keep the one original chart, same physical
point and countable exceptional set from q:14. On one actual blowup
all order-varying line bundles have the literal signed classes; use
their existing Gamma identifications to fix one family and interpolate
the corrected rank. No new genericity or assumed endpoint vanishing. -/
namespace BiranII.OriginalFiniteTwoStageSignedOrdinaryAffineInterpolation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter BiranII.OriginalOrdinarySingletonGlobalFrame
open BiranII.OriginalFiniteTwoStageSignedOrdinarySingletonRank
open BiranII.OriginalFiniteTwoStageVeryGeneralSignedOrdinarySingleton
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra


/-- An affine majorant at the two ends of a discretely convex sequence
dominates it throughout the interval. Work with first differences of
the sequence minus the affine function; no continuity assertion. -/
private theorem affine_dominance_of_discrete_midpoint
    (f : ℕ → ℝ) (hf : ∀ n, 2*f (n+1) ≤ f n + f (n+2))
    (A B : ℝ) (lo mid hi : ℕ) (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (hlo : f lo ≤ A*(lo : ℝ)+B) (hhi : f hi ≤ A*(hi : ℝ)+B) :
    f mid ≤ A*(mid : ℝ)+B := by
  let g (n : ℕ) := f n - (A*(n : ℝ)+B)
  let δ (n : ℕ) := g (n+1) - g n
  have hG (n : ℕ) : 2*g (n+1) ≤ g n + g (n+2) := by
    dsimp [g]
    push_cast
    nlinarith only [hf n]
  have hMono : Monotone δ := monotone_nat_of_le_succ (fun n => by
    change g (n+1) - g n ≤ g (n+2) - g (n+1)
    linarith only [hG n])
  have hl : g lo ≤ 0 := sub_nonpos.mpr hlo
  have hh : g hi ≤ 0 := sub_nonpos.mpr hhi
  apply sub_nonpos.mp
  change g mid ≤ 0
  by_contra! hmid
  by_cases hex : ∃ i : ℕ, lo ≤ i ∧ i < mid ∧ g i < g (i+1)
  · obtain ⟨i,_hli,him,hpos⟩ := hex
    have hδ : 0 < δ i := sub_pos.mpr hpos
    have hInc (r : ℕ) : g mid ≤ g (mid+r) := by
      induction r with
      | zero => exact le_rfl
      | succ r ih =>
        have hd : 0 < δ (mid+r) := hδ.trans_le (hMono (by omega))
        have hDiff : 0 < g ((mid+r)+1) - g (mid+r) := hd
        have hNext : g (mid+r) ≤ g (mid+(r+1)) := by
          change g (mid+r) ≤ g ((mid+r)+1)
          exact (sub_pos.mp hDiff).le
        exact ih.trans hNext
    have h := hInc (hi-mid)
    rw [Nat.add_sub_of_le hmh] at h
    exact (not_lt_of_ge (h.trans hh)) hmid
  · have hDec (r : ℕ) : r ≤ mid-lo → g (lo+r) ≤ g lo := by
      induction r with
      | zero =>
        intro _
        exact le_rfl
      | succ r ih =>
        intro hr
        have hslot : lo+r < mid := by omega
        have hNext : g (lo+(r+1)) ≤ g (lo+r) := by
          change g ((lo+r)+1) ≤ g (lo+r)
          apply le_of_not_gt
          intro h
          exact hex ⟨lo+r,by omega,hslot,h⟩
        exact hNext.trans (ih (by omega))
    have h := hDec (mid-lo) le_rfl
    rw [Nat.add_sub_of_le hlm] at h
    exact (not_lt_of_ge (h.trans hl)) hmid

private theorem corrected_rank_affine_bound
    (g : ℕ → ℕ)
    (hg : ∀ n, 2*g (n+1) ≤ g n + g (n+2)+1)
    (c A B : ℝ) (lo mid hi : ℕ) (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (hlo : (g lo : ℝ) + ((lo : ℝ)-c)^2/2 ≤ A*(lo : ℝ)+B)
    (hhi : (g hi : ℝ) + ((hi : ℝ)-c)^2/2 ≤ A*(hi : ℝ)+B) :
    (g mid : ℝ) + ((mid : ℝ)-c)^2/2 ≤ A*(mid : ℝ)+B := by
  let f (r : ℕ) := (g r : ℝ) + ((r : ℝ)-c)^2/2
  have hF (n : ℕ) : 2*f (n+1) ≤ f n + f (n+2) := by
    have h : 2*(g (n+1) : ℝ) ≤ (g n : ℝ)+(g (n+2) : ℝ)+1 := by
      exact_mod_cast hg n
    dsimp [f]
    push_cast
    nlinarith only [h]
  exact affine_dominance_of_discrete_midpoint f hF A B lo mid hi hlm hmh hlo hhi

/-- One fixed actual signed line for each order, simultaneous adjacent
convexity, and the genuine corrected affine interpolation. The offset
c permits the signed shift t=c-r of the paper. -/
def SignedOrdinaryMovingAffineData {k : Type u} [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ρ : Type z} [Fintype ρ]
    (q : Option ρ → (Spec (CommRingCat.of k) ⟶ Y))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (nH : ρ → ℤ) : Prop :=
    let I₂ : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let W (r : ℕ) : Option ρ → ℤ := fun b => b.elim (r : ℤ) nH
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ b, ((q b).ker.comap β).IsEffectiveCartier)
      (M : ℕ → InvertibleSheaf X),
      let C (r : ℕ) := LineBundleClass.pullback β (mk QB) *
        (∏ b, mk (hCart b).toInvertibleSheaf ^ W r b)
      (∀ r, mk (M r) = C r) ∧
      (∀ r, HasNativeCofinalFrames (M r).obj) ∧
      (∀ r, Module.Finite k Γ((M r).obj,⊤)) ∧
      (∀ n : ℕ, 2 * Module.finrank k Γ((M (n+1)).obj,⊤) ≤
        Module.finrank k Γ((M n).obj,⊤) + Module.finrank k Γ((M (n+2)).obj,⊤) + 1) ∧
      (∀ (c A B : ℝ) (lo mid hi : ℕ), lo ≤ mid → mid ≤ hi →
        ((Module.finrank k Γ((M lo).obj,⊤) : ℝ) + ((lo : ℝ)-c)^2/2 ≤
          A*(lo : ℝ)+B) →
        ((Module.finrank k Γ((M hi).obj,⊤) : ℝ) + ((hi : ℝ)-c)^2/2 ≤
          A*(hi : ℝ)+B) →
        (Module.finrank k Γ((M mid).obj,⊤) : ℝ) + ((mid : ℝ)-c)^2/2 ≤
          A*(mid : ℝ)+B) ∧
      ∀ (r : ℕ) (N : InvertibleSheaf X), mk N = C r →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ((M r).obj,⊤))

private theorem actual_signed_ordinary_affine_from_all
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of K)) {σ : Type z} [Fintype σ]
    (q : Option σ → (Spec (CommRingCat.of K) ⟶ Y)) (Q : Y.Modules)
    (nH : σ → ℤ)
    (hAll : ∀ n : ℕ, ∃ hQ : HasNativeCofinalFrames Q,
      SignedOrdinaryMovingClassData π q Q hQ nH n) :
    ∃ hQ : HasNativeCofinalFrames Q,
    let I₂ : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let W (r : ℕ) : Option σ → ℤ := fun b => b.elim (r : ℤ) nH
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ b, ((q b).ker.comap β).IsEffectiveCartier)
      (M : ℕ → InvertibleSheaf X),
      let C (r : ℕ) := LineBundleClass.pullback β (mk QB) *
        (∏ b, mk (hCart b).toInvertibleSheaf ^ W r b)
      (∀ r, mk (M r) = C r) ∧
      (∀ r, HasNativeCofinalFrames (M r).obj) ∧
      (∀ r, Module.Finite K Γ((M r).obj,⊤)) ∧
      (∀ n : ℕ, 2 * Module.finrank K Γ((M (n+1)).obj,⊤) ≤
        Module.finrank K Γ((M n).obj,⊤) + Module.finrank K Γ((M (n+2)).obj,⊤) + 1) ∧
      (∀ (c A B : ℝ) (lo mid hi : ℕ), lo ≤ mid → mid ≤ hi →
        ((Module.finrank K Γ((M lo).obj,⊤) : ℝ) + ((lo : ℝ)-c)^2/2 ≤
          A*(lo : ℝ)+B) →
        ((Module.finrank K Γ((M hi).obj,⊤) : ℝ) + ((hi : ℝ)-c)^2/2 ≤
          A*(hi : ℝ)+B) →
        (Module.finrank K Γ((M mid).obj,⊤) : ℝ) + ((mid : ℝ)-c)^2/2 ≤
          A*(mid : ℝ)+B) ∧
      ∀ (r : ℕ) (N : InvertibleSheaf X), mk N = C r →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[K] Γ((M r).obj,⊤)) := by
  classical
  obtain ⟨hQ,h0⟩ := hAll 0
  refine ⟨hQ,?_⟩
  let I₂ : Y.IdealSheafData := ⨅ b, (q b).ker
  let X := I₂.blowup
  let β := I₂.blowupToBase
  let _ : X.Over (Spec (CommRingCat.of K)) := ⟨β ≫ π⟩
  obtain ⟨hCart,M,hClass,hFrame,hFin,_hStep,hSame⟩ := h0
  have hConv (n : ℕ) :
      2 * Module.finrank K Γ((M (n+1)).obj,⊤) ≤
        Module.finrank K Γ((M n).obj,⊤) + Module.finrank K Γ((M (n+2)).obj,⊤) + 1 := by
    obtain ⟨_hQ',hn⟩ := hAll n
    have hn' : SignedOrdinaryMovingClassData π q Q hQ nH n := hn
    obtain ⟨hCart',N,_hClassN,_hFrameN,_hFinN,hStep,hSameN⟩ := hn'
    have hCartEq : hCart' = hCart := Subsingleton.elim _ _
    subst hCart'
    have hDim (r : ℕ) :
        Module.finrank K Γ((M r).obj,⊤) = Module.finrank K Γ((N r).obj,⊤) := by
      obtain ⟨e⟩ := hSameN r (M r) (hClass r)
      exact e.finrank_eq
    rw [hDim (n+1),hDim n,hDim (n+2)]
    exact hStep
  refine ⟨hCart,M,hClass,hFrame,hFin,hConv,?_,hSame⟩
  intro c A B lo mid hi hlm hmh hlo hhi
  exact corrected_rank_affine_bound (fun r => Module.finrank K Γ((M r).obj,⊤))
    hConv c A B lo mid hi hlm hmh hlo hhi

theorem actual_original_finite_two_stage_very_general_signed_ordinary_affine_interpolation
    (p : ι → k × k) (hp : Function.Injective p)
    {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let _ : X₁.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround p⟩
    ∃ a : k, (∀ j, a ≠ (p j).1) ∧
      ∃ hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0,
        ∃ v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ X₁,
          IsOpenImmersion v ∧
          IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
            (ordinarySingletonPlaneChart p a) β₁ ∧
          v ≫ β₁ = ordinarySingletonPlaneChart p a ∧
          ∃ bad : Set k, bad.Countable ∧ (∃ t : k, t ∉ bad) ∧
            ∀ t : k, t ∉ bad →
              let m := originalOrdinarySingletonMark p a hs v t
              let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ X₁) := fun b => b.elim m q
              m ≫ β₁ = originalPointX₀ a t ∧
              (∀ b, q' b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k))) ∧
              Function.Injective (fun b => q' b (⊥ : PrimeSpectrum k)) ∧
              ∀ (nV : ι → ℕ) (degree : ℤ) (nH : ρ → ℤ) (_hnH : ∀ b, -1 ≤ nH b),
                let L := originalFiniteProjectiveWeightedLine p nV degree
                ∃ hL : HasNativeCofinalFrames L,
                  SignedOrdinaryMovingAffineData (originalGlobalFirstGround p) q' L hL nH := by
  classical
  intro X₁ β₁ over₁
  let _ : X₁.Over (Spec (CommRingCat.of k)) := over₁
  obtain ⟨a,ha,hs,v,hOpen,hPB,hv,bad,hBad,hEx,hAll⟩ :=
    actual_original_finite_two_stage_very_general_signed_ordinary_singleton
      p hp q hq hDistinct
  refine ⟨a,ha,hs,v,hOpen,hPB,hv,bad,hBad,hEx,?_⟩
  intro t ht
  let m := originalOrdinarySingletonMark p a hs v t
  let q' : Option ρ → (Spec (CommRingCat.of k) ⟶ X₁) := fun b => b.elim m q
  obtain ⟨hMarked,hGround,hInj,hRank⟩ := hAll t ht
  refine ⟨hMarked,hGround,hInj,?_⟩
  intro nV degree nH hnH
  let L := originalFiniteProjectiveWeightedLine p nV degree
  exact actual_signed_ordinary_affine_from_all (originalGlobalFirstGround p) q' L nH
    (fun n => hRank nV degree nH hnH n)

end
end BiranII.OriginalFiniteTwoStageSignedOrdinaryAffineInterpolation
