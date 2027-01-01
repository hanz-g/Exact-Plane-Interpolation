import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform numerical end of original Lemma 11.3. The only geometric
estimate still passed as input is the actual all-moving member bound
for K>0. The small moving-degree branch uses the independent plane h⁰
bound. An explicit uniform radius threshold handles every choice of
moving degree and direction in the indicated bounded range. -/
namespace BiranII.OriginalMovingUniformEstimate
set_option autoImplicit false
noncomputable section

theorem original_moving_uniform_estimate
    (C S N κmin κmax : ℝ)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hN : 0 ≤ N)
    (hκmin : 0 < κmin) (hκmax : 0 ≤ κmax)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧
      ∀ (R d H Q K s κ : ℝ), T ≤ R →
        0 ≤ d → d ≤ R+C → H ≤ (d+2)^2 →
        0 ≤ Q → Q ≤ 2*d*s → 0 ≤ s → s ≤ S →
        κmin ≤ κ → κ ≤ κmax →
        (K-κ*d)^2 ≤ 2*N*d*s →
        (0 < K → H ≤ 1 + max (Real.sqrt Q + Q/2) (K/2)) →
        H/R ≤ max s (κ/2) + ε := by
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : 0 < δ^2 := pow_pos hδ 2
  have hk2 : 0 < κmin^2 := pow_pos hκmin 2
  let D₀ := 1 + (2*N*S)/κmin^2
  have hd₀ : 0 < D₀ := by dsimp [D₀]; positivity
  let A := (D₀+2)^2/δ
  let A₁ := 1/δ
  let A₂ := C*S/δ
  let A₃ := κmax*C/δ
  let A₄ := 4*S/δ^2
  let A₅ := 4*N*S/δ^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hA₃ : 0 ≤ A₃ := by dsimp only [A₃]; positivity
  have hA₄ : 0 ≤ A₄ := by dsimp only [A₄]; positivity
  have hA₅ : 0 ≤ A₅ := by dsimp only [A₅]; positivity
  let T := 1+C+A+A₁+A₂+A₃+A₄+A₅
  have hT : 0 < T := by dsimp only [T]; linarith only [hC,hA,hA₁,hA₂,hA₃,hA₄,hA₅]
  refine ⟨T,hT,?_⟩
  intro R d H Q K s κ hR hd hdR hH _hQ hQupper hs hsS hκ hκ' hErr hMove
  have hRpos := hT.trans_le hR
  have hRC : C ≤ R := by dsimp only [T] at hR; linarith only [hR,hA,hA₁,hA₂,hA₃,hA₄,hA₅]
  have hRA : A ≤ R := by dsimp only [T] at hR; linarith only [hR,hC,hA₁,hA₂,hA₃,hA₄,hA₅]
  have hRA₁ : A₁ ≤ R := by dsimp only [T] at hR; linarith only [hR,hC,hA,hA₂,hA₃,hA₄,hA₅]
  have hRA₂ : A₂ ≤ R := by dsimp only [T] at hR; linarith only [hR,hC,hA,hA₁,hA₃,hA₄,hA₅]
  have hRA₃ : A₃ ≤ R := by dsimp only [T] at hR; linarith only [hR,hC,hA,hA₁,hA₂,hA₄,hA₅]
  have hRA₄ : A₄ ≤ R := by dsimp only [T] at hR; linarith only [hR,hC,hA,hA₁,hA₂,hA₃,hA₅]
  have hRA₅ : A₅ ≤ R := by dsimp only [T] at hR; linarith only [hR,hC,hA,hA₁,hA₂,hA₃,hA₄]
  let V := max s (κ/2)
  have hV : 0 ≤ V := hs.trans (le_max_left _ _)
  have hVs : s ≤ V := le_max_left _ _
  have hVκ : κ/2 ≤ V := le_max_right _ _
  have hκpos : 0 < κ := hκmin.trans_le hκ
  apply (div_le_iff₀ hRpos).2
  change H ≤ (V+ε)*R
  by_cases hD : d ≤ D₀
  · have hPow : (d+2)^2 ≤ (D₀+2)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hD]) 2
    have hSmall : (D₀+2)^2 ≤ R*δ := (div_le_iff₀ hδ).mp hRA
    have hδV : δ ≤ V+ε := by dsimp [δ]; linarith only [hV,hε]
    calc
      H ≤ (d+2)^2 := hH
      _ ≤ (D₀+2)^2 := hPow
      _ ≤ R*δ := hSmall
      _ = δ*R := mul_comm _ _
      _ ≤ (V+ε)*R := mul_le_mul_of_nonneg_right hδV hRpos.le
  have hdpos : 0 < d := hd₀.trans (lt_of_not_ge hD)
  have hKpos : 0 < K := by
    by_contra hK
    have hKn : K ≤ 0 := le_of_not_gt hK
    have hLower : κmin*d ≤ -(K-κ*d) := by
      have h := mul_le_mul_of_nonneg_right hκ hd
      linarith only [h,hKn]
    have hLowerSq := pow_le_pow_left₀ (mul_nonneg hκmin.le hd) hLower 2
    have hUpper : 2*N*d*s ≤ 2*N*d*S :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hDgt : (2*N*S)/κmin^2 < d := by
      have hD' : D₀ < d := lt_of_not_ge hD
      dsimp only [D₀] at hD'
      linarith only [hD']
    have hDgt' := (div_lt_iff₀ hk2).mp hDgt
    have hContra := mul_lt_mul_of_pos_right hDgt' hdpos
    nlinarith only [hLowerSq,hErr,hUpper,hContra]
  have hd2 : d ≤ 2*R := by linarith only [hdR,hRC]
  have hQ₁ : 2*d*s ≤ 2*d*S := mul_le_mul_of_nonneg_left hsS (by positivity)
  have hQ₂ : d*(2*S) ≤ (2*R)*(2*S) :=
    mul_le_mul_of_nonneg_right hd2 (by positivity)
  have hQ₃ : 4*S ≤ R*δ^2 := (div_le_iff₀ hδ2).mp hRA₄
  have hQ₄ := mul_le_mul_of_nonneg_right hQ₃ hRpos.le
  have hQsq : Q ≤ (δ*R)^2 := by nlinarith only [hQupper,hQ₁,hQ₂,hQ₄]
  have hRoot : Real.sqrt Q ≤ δ*R := Real.sqrt_le_iff.mpr ⟨by positivity,hQsq⟩
  have hE₁ : 2*N*d*s ≤ 2*N*d*S := mul_le_mul_of_nonneg_left hsS (by positivity)
  have hE₂ : d*(2*N*S) ≤ (2*R)*(2*N*S) :=
    mul_le_mul_of_nonneg_right hd2 (by positivity)
  have hE₃ : 4*N*S ≤ R*δ^2 := (div_le_iff₀ hδ2).mp hRA₅
  have hE₄ := mul_le_mul_of_nonneg_right hE₃ hRpos.le
  have hEsq : (K-κ*d)^2 ≤ (δ*R)^2 := by nlinarith only [hErr,hE₁,hE₂,hE₄]
  have hKerr : K-κ*d ≤ δ*R := le_of_sq_le_sq hEsq (by positivity)
  have hCs : C*s ≤ C*S := mul_le_mul_of_nonneg_left hsS hC
  have hCsR : C*S ≤ R*δ := (div_le_iff₀ hδ).mp hRA₂
  have hDs : d*s ≤ (R+C)*s := mul_le_mul_of_nonneg_right hdR hs
  have hQhalf : Q/2 ≤ R*s+δ*R := by
    nlinarith only [hQupper,hCs,hCsR,hDs]
  have hCκ : κ*C ≤ κmax*C := mul_le_mul_of_nonneg_right hκ' hC
  have hCκR : κmax*C ≤ R*δ := (div_le_iff₀ hδ).mp hRA₃
  have hDκ : κ*d ≤ κ*(R+C) := mul_le_mul_of_nonneg_left hdR hκpos.le
  have hKhalf : K/2 ≤ R*(κ/2)+δ*R := by
    nlinarith only [hKerr,hCκ,hCκR,hDκ]
  have hVRs := mul_le_mul_of_nonneg_left hVs hRpos.le
  have hVRκ := mul_le_mul_of_nonneg_left hVκ hRpos.le
  have hδR : 0 ≤ δ*R := mul_nonneg hδ.le hRpos.le
  have hB₁ : Real.sqrt Q+Q/2 ≤ R*V+2*δ*R := by
    linarith only [hRoot,hQhalf,hVRs]
  have hB₂ : K/2 ≤ R*V+2*δ*R := by linarith only [hKhalf,hVRκ,hδR]
  have hB := max_le hB₁ hB₂
  have hOne : 1 ≤ R*δ := (div_le_iff₀ hδ).mp hRA₁
  have h3δ : 3*δ ≤ ε := by dsimp [δ]; linarith only [hε]
  have h3δR := mul_le_mul_of_nonneg_right h3δ hRpos.le
  have hMove' := hMove hKpos
  nlinarith only [hMove',hB,hOne,h3δR]
end
end BiranII.OriginalMovingUniformEstimate
