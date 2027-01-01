import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-! The exact finite v=1 transition majorant used in retained Paper II
§11.1.  The affine dominance proof below is the existing proof from
BiranIIOriginalFiniteTwoStageSignedOrdinaryAffineInterpolation,
exported here solely because the verified original declaration is
private.  No new geometric or interpolation rank assumption is made.
The endpoint choices use the actual integral degree, with a strict
lower endpoint even when the real boundary is an integer. -/
namespace BiranII.OriginalSignedTransitionAffineMajorant
set_option autoImplicit false
noncomputable section

theorem affine_dominance_of_discrete_midpoint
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

theorem original_degree_transition_ceil_endpoints
    (u κ η : ℝ) (hη : 0 < η) (hκ : 0 ≤ κ) (hu : η < u) :
    let lo : ℕ := ⌈u-η⌉₊-1
    let hi : ℕ := ⌈u+κ+η⌉₊
    (-1-η ≤ (lo : ℝ)-u ∧ (lo : ℝ)-u < -η) ∧
    (κ+η ≤ (hi : ℝ)-u ∧ (hi : ℝ)-u < κ+η+1) := by
  intro lo hi
  have hLoPos : 0 < ⌈u-η⌉₊ := Nat.ceil_pos.mpr (sub_pos.mpr hu)
  have hLoSuc : lo+1 = ⌈u-η⌉₊ := by
    change ⌈u-η⌉₊-1+1 = ⌈u-η⌉₊
    omega
  have hLoCast : (lo : ℝ)+1 = (⌈u-η⌉₊ : ℝ) := by exact_mod_cast hLoSuc
  have hLoLe := Nat.le_ceil (u-η)
  have hLoLt := Nat.ceil_lt_add_one (show 0 ≤ u-η by linarith only [hu])
  have hHiLe : u+κ+η ≤ (hi : ℝ) := Nat.le_ceil _
  have hHiLt : (hi : ℝ) < u+κ+η+1 :=
    Nat.ceil_lt_add_one (show 0 ≤ u+κ+η by linarith only [hκ,hη,hu])
  exact ⟨⟨by linarith only [hLoCast,hLoLe],by linarith only [hLoCast,hLoLt]⟩,
    ⟨by linarith only [hHiLe],by linarith only [hHiLt]⟩⟩

theorem original_degree_transition_affine_majorant
    (g : ℕ → ℕ) (χ : ℕ → ℤ) (u κ η R U A B : ℝ) (d : ℕ)
    (hR : 0 < R) (hη : 0 < η) (hκ : 0 ≤ κ) (hu : η < u)
    (hU : |u-R| ≤ U) (hA : U+κ+η+1 ≤ A) (hB : 0 ≤ B)
    (hD : |(d : ℝ)-R| ≤ A)
    (hConv : ∀ j : ℕ, 2*g (j+1) ≤ g j+g (j+2))
    (hNeg : ∀ j : ℕ, (j : ℝ)-u < 0 → g j = 0)
    (hPos : ∀ j : ℕ, κ+η ≤ (j : ℝ)-u → (g j : ℤ) = χ j)
    (hEuler : ∀ j : ℕ, |(j : ℝ)-R| ≤ A →
      |2*(χ j : ℝ)-2*R*((j : ℝ)-u-κ/2)| ≤ B) :
    let s := (d : ℝ)-u
    (g d : ℝ)/R ≤ max 0 (max (s-κ/2) ((s+1)/2)) + η/2 + B/(2*R) := by
  intro s
  let L := max 0 (max (s-κ/2) ((s+1)/2))
  have hL₀ : 0 ≤ L := le_max_left _ _
  have hL₁ : s-κ/2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂ : (s+1)/2 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hTargetEq : (L + η/2 + B/(2*R))*R = R*L + R*η/2+B/2 := by
    field_simp [hR.ne']
  apply (div_le_iff₀ hR).mpr
  change (g d : ℝ) ≤ (L+η/2+B/(2*R))*R
  rw [hTargetEq]
  by_cases hLow : s < 0
  · rw [hNeg d hLow,Nat.cast_zero]
    have hP₁ := mul_nonneg hR.le hL₀
    have hP₂ := mul_nonneg hR.le hη.le
    nlinarith only [hP₁,hP₂,hB]
  by_cases hHigh : κ+η ≤ s
  · have hE := (abs_le.mp (hEuler d hD)).2
    have hχ : (g d : ℝ) = (χ d : ℝ) := by exact_mod_cast hPos d hHigh
    have hG : (g d : ℝ) ≤ R*(s-κ/2)+B/2 := by
      change 2*(χ d : ℝ)-2*R*(s-κ/2) ≤ B at hE
      rw [hχ]
      nlinarith only [hE]
    have hP₁ := mul_le_mul_of_nonneg_left hL₁ hR.le
    have hP₂ := mul_nonneg hR.le hη.le
    nlinarith only [hG,hP₁,hP₂]
  let lo : ℕ := ⌈u-η⌉₊-1
  let hi : ℕ := ⌈u+κ+η⌉₊
  have hEnds := original_degree_transition_ceil_endpoints u κ η hη hκ hu
  obtain ⟨⟨hLoL,hLoU⟩,⟨hHiL,hHiU⟩⟩ := hEnds
  have hl : lo ≤ d := by
    have h : (lo : ℝ) ≤ (d : ℝ) := by
      change (lo : ℝ)-u < -η at hLoU
      have hs : 0 ≤ (d : ℝ)-u := le_of_not_gt hLow
      linarith only [hLoU,hη,hs]
    exact_mod_cast h
  have hh : d ≤ hi := by
    have h : (d : ℝ) ≤ (hi : ℝ) := by
      change κ+η ≤ (hi : ℝ)-u at hHiL
      have hs : (d : ℝ)-u < κ+η := lt_of_not_ge hHigh
      linarith only [hHiL,hs]
    exact_mod_cast h
  change -1-η ≤ (lo : ℝ)-u at hLoL
  change (lo : ℝ)-u < -η at hLoU
  change κ+η ≤ (hi : ℝ)-u at hHiL
  change (hi : ℝ)-u < κ+η+1 at hHiU
  have hHiD : |(hi : ℝ)-R| ≤ A := by
    have hU' := abs_le.mp hU
    exact abs_le.mpr ⟨by linarith only [hU'.1,hHiL,hA,hκ,hη],
      by linarith only [hU'.2,hHiU,hA]⟩
  have hZero : g lo = 0 := hNeg lo (by linarith only [hLoU,hη])
  have hχ : (g hi : ℝ) = (χ hi : ℝ) := by exact_mod_cast hPos hi hHiL
  have hE := (abs_le.mp (hEuler hi hHiD)).2
  have hG : (g hi : ℝ) ≤ R*((hi : ℝ)-u-κ/2)+B/2 := by
    rw [hχ]
    nlinarith only [hE]
  have hLoBound : (g lo : ℝ) ≤
      (R/2)*(lo : ℝ)+(R/2)*(1+η-u)+B/2 := by
    rw [hZero,Nat.cast_zero]
    have hP := mul_nonneg (show 0 ≤ R/2 by positivity)
      (show 0 ≤ (lo : ℝ)-u+1+η by linarith only [hLoL])
    nlinarith only [hP,hB]
  have hHiBound : (g hi : ℝ) ≤
      (R/2)*(hi : ℝ)+(R/2)*(1+η-u)+B/2 := by
    have hT : (hi : ℝ)-u-κ/2 ≤ ((hi : ℝ)-u+1+η)/2 := by
      linarith only [hHiU]
    have hP := mul_le_mul_of_nonneg_left hT hR.le
    nlinarith only [hG,hP]
  have hRConv (j : ℕ) : 2*(g (j+1) : ℝ) ≤ (g j : ℝ)+(g (j+2) : ℝ) := by
    exact_mod_cast hConv j
  have hAff := affine_dominance_of_discrete_midpoint (fun j => (g j : ℝ)) hRConv
    (R/2) ((R/2)*(1+η-u)+B/2) lo d hi hl hh
    (by simpa only [add_assoc] using hLoBound) (by simpa only [add_assoc] using hHiBound)
  have hP := mul_le_mul_of_nonneg_left hL₂ hR.le
  change R*((((d : ℝ)-u)+1)/2) ≤ R*L at hP
  nlinarith only [hAff,hP]

end
end BiranII.OriginalSignedTransitionAffineMajorant
