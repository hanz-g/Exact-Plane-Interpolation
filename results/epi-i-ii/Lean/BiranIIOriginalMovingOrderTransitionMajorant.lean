import BiranIIOriginalSignedTransitionAffineMajorant
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact variable-step transition arithmetic of Paper II §11.1.
Unlike the degree step, changing a first-direction order has arbitrary
positive step v and a one-unit defect in discrete convexity. The
correction is centered at the ACTUAL order m, so bounded shifts cost
only O(1), not O(m²). The two endpoint orders use ceil/floor+1,
including exact integral boundary cases. -/
namespace BiranII.OriginalMovingOrderTransitionMajorant
open BiranII.OriginalSignedTransitionAffineMajorant
set_option autoImplicit false
noncomputable section

theorem original_moving_order_transition_endpoints
    (s κ η v C : ℝ) (m : ℕ) (hv : 0 < v) (hη : 0 < η)
    (_hκ : 0 ≤ κ) (hs : 0 ≤ s) (hsU : s ≤ κ+η)
    (hC : κ+2*η+v ≤ C*v)
    (hm : ⌈(κ+η-s)/v⌉₊ ≤ m) :
    let lo := m-⌈(κ+η-s)/v⌉₊
    let hi := m+⌊(s+η)/v⌋₊+1
    let S (r : ℕ) := s+v*((m:ℝ)-(r:ℝ))
    lo ≤ m ∧ m ≤ hi ∧
      (κ+η ≤ S lo ∧ S lo < κ+η+v) ∧
      (-v-η ≤ S hi ∧ S hi < -η) ∧
      |(lo:ℝ)-(m:ℝ)| ≤ C ∧ |(hi:ℝ)-(m:ℝ)| ≤ C := by
  intro lo hi S
  let p : ℕ := ⌈(κ+η-s)/v⌉₊
  let q : ℕ := ⌊(s+η)/v⌋₊
  have hp₀ : (κ+η-s)/v ≤ (p:ℝ) := Nat.le_ceil _
  have hp₁ : (p:ℝ) < (κ+η-s)/v+1 :=
    Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hsU) hv.le)
  have hq₀ : (q:ℝ) ≤ (s+η)/v := Nat.floor_le (div_nonneg (add_nonneg hs hη.le) hv.le)
  have hq₁ : (s+η)/v < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hpL : κ+η-s ≤ (p:ℝ)*v := (div_le_iff₀ hv).mp hp₀
  have hpU : (p:ℝ)*v < κ+η-s+v := by
    have h := mul_lt_mul_of_pos_right hp₁ hv
    rw [add_mul,div_mul_cancel₀ _ hv.ne',one_mul] at h
    exact h
  have hqL : (q:ℝ)*v ≤ s+η := (le_div_iff₀ hv).mp hq₀
  have hqU : s+η < ((q:ℝ)+1)*v := (div_lt_iff₀ hv).mp hq₁
  have hLo : (lo:ℝ) = (m:ℝ)-(p:ℝ) := Nat.cast_sub hm
  have hHi : (hi:ℝ) = (m:ℝ)+(q:ℝ)+1 := by
    change ((m+q+1 : ℕ):ℝ) = _
    simp only [Nat.cast_add,Nat.cast_one]
  have hSL : S lo = s+v*(p:ℝ) := by
    change s+v*((m:ℝ)-(lo:ℝ)) = _
    rw [hLo]
    ring
  have hSH : S hi = s-v*((q:ℝ)+1) := by
    change s+v*((m:ℝ)-(hi:ℝ)) = _
    rw [hHi]
    ring
  have hpC : (p:ℝ) ≤ C := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [hpU,hs,hη,hC]
  have hqC : (q:ℝ)+1 ≤ C := by
    apply le_of_mul_le_mul_right _ hv
    nlinarith only [hqL,hsU,hC]
  have hLoAbs : |(lo:ℝ)-(m:ℝ)| ≤ C := by
    rw [show (lo:ℝ)-(m:ℝ) = -(p:ℝ) by linarith only [hLo],
      abs_neg,abs_of_nonneg (Nat.cast_nonneg p)]
    exact hpC
  have hHiAbs : |(hi:ℝ)-(m:ℝ)| ≤ C := by
    rw [show (hi:ℝ)-(m:ℝ) = (q:ℝ)+1 by linarith only [hHi],
      abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)+1)]
    exact hqC
  refine ⟨Nat.sub_le _ _,by change m≤m+q+1; omega,?_,?_,hLoAbs,hHiAbs⟩
  · rw [hSL]
    constructor <;> nlinarith only [hpL,hpU]
  · rw [hSH]
    constructor <;> nlinarith only [hqL,hqU]

theorem original_moving_order_corrected_affine_majorant
    (g : ℕ → ℕ) (χ : ℕ → ℤ) (m lo hi : ℕ)
    (s κ η v R B C : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hLM : lo ≤ m) (hMH : m ≤ hi)
    (hConv : ∀ j : ℕ, 2*g (j+1) ≤ g j+g (j+2)+1)
    (hLoRad : |(lo:ℝ)-(m:ℝ)| ≤ C)
    (hHiRad : |(hi:ℝ)-(m:ℝ)| ≤ C)
    (hLo : s+v*((m:ℝ)-(lo:ℝ)) ≤ κ+η+v)
    (hHi : -v-η ≤ s+v*((m:ℝ)-(hi:ℝ)))
    (hZero : g hi=0) (hPos : (g lo:ℤ)=χ lo)
    (hEuler : 2*(χ lo:ℝ) ≤ 2*R*(s+v*((m:ℝ)-(lo:ℝ))-κ/2)+B) :
    2*(g m:ℝ)/R ≤ s+v+η+(B+C^2)/R := by
  let S (j : ℕ) := s+v*((m:ℝ)-(j:ℝ))
  let f (j : ℕ) := (g j:ℝ)+((j:ℝ)-(m:ℝ))^2/2
  let A := -R*v/2
  let B' := R/2*(s+v*(m:ℝ)+v+η)+(B+C^2)/2
  have hF (j : ℕ) : 2*f (j+1) ≤ f j+f (j+2) := by
    have h : 2*(g (j+1):ℝ) ≤ (g j:ℝ)+(g (j+2):ℝ)+1 := by exact_mod_cast hConv j
    dsimp [f]
    push_cast
    nlinarith only [h]
  have hAff (j : ℕ) : A*(j:ℝ)+B' = R/2*(S j+v+η)+(B+C^2)/2 := by
    dsimp [A,B',S]
    ring
  have hLoSq : ((lo:ℝ)-(m:ℝ))^2 ≤ C^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) hC).mpr hLoRad
    simpa only [sq_abs] using h
  have hHiSq : ((hi:ℝ)-(m:ℝ))^2 ≤ C^2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) hC).mpr hHiRad
    simpa only [sq_abs] using h
  have hχ : (g lo:ℝ) = (χ lo:ℝ) := by exact_mod_cast hPos
  have hL : S lo-κ/2 ≤ (S lo+v+η)/2 := by
    change s+v*((m:ℝ)-(lo:ℝ))-κ/2 ≤ (s+v*((m:ℝ)-(lo:ℝ))+v+η)/2
    linarith only [hLo]
  have hE : 2*(g lo:ℝ) ≤ 2*R*(S lo-κ/2)+B := by
    rw [hχ]
    exact hEuler
  have hlo : f lo ≤ A*(lo:ℝ)+B' := by
    rw [hAff]
    have hMul := mul_le_mul_of_nonneg_left hL hR.le
    change (g lo:ℝ)+((lo:ℝ)-(m:ℝ))^2/2 ≤ R/2*(S lo+v+η)+(B+C^2)/2
    nlinarith only [hE,hMul,hLoSq]
  have hhi : f hi ≤ A*(hi:ℝ)+B' := by
    rw [hAff]
    have hN : 0 ≤ S hi+v+η := by
      change 0 ≤ s+v*((m:ℝ)-(hi:ℝ))+v+η
      linarith only [hHi]
    have hMul := mul_nonneg hR.le hN
    change (g hi:ℝ)+((hi:ℝ)-(m:ℝ))^2/2 ≤ R/2*(S hi+v+η)+(B+C^2)/2
    rw [hZero,Nat.cast_zero]
    nlinarith only [hHiSq,hMul,hB]
  have hMid := affine_dominance_of_discrete_midpoint f hF A B' lo m hi hLM hMH hlo hhi
  have hFm : f m=(g m:ℝ) := by simp [f]
  have hSm : S m=s := by simp [S]
  rw [hFm,hAff,hSm] at hMid
  apply (div_le_iff₀ hR).mpr
  rw [add_mul,div_mul_cancel₀ _ hR.ne']
  nlinarith only [hMid]

end
end BiranII.OriginalMovingOrderTransitionMajorant
