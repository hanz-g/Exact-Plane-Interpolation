import EPIPaperICommonEffectiveSplit

/-! Euclidean caps, their exact scale bounds and the Euler index -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! A closed chordal cap in projection coordinates -/
namespace Row

def cosine (j : Row) := 1-j.rho^2/2

theorem cosine_pos (j : Row) : 0 < j.cosine := by cases j <;> norm_num [cosine,rho]

theorem parameters (j : Row) : 0 < j.rho ∧ 0 < j.v ∧ j.v ≤ 0.000001807 ∧
    10*j.rho^2 < j.v*j.cosine^2 := by cases j <;> norm_num [cosine,rho,v]

theorem cap_margin (j : Row) :
    0 < j.α ∧ 0 < j.β ∧ j.v < 10*j.α^2 ∧ j.v < 15*j.β^2 ∧
    j.α ≤ 9*j.β ∧ j.β ≤ 9*j.α := by
  cases j <;> norm_num [α,β,v]

end Row

/-- The angular condition uses the normalized Euclidean distance, not an angle in radians. -/
structure Cone (j : Row) (M R : ℝ) : Prop where
  posM : 0 < M
  posR : 0 < R
  projection : R*j.cosine ≤ r*M
  threshold : j=.large → 500000 ≤ M

theorem root_pos : 0 < r := by linarith only [root_bounds.1]

theorem norm_threshold {M R : ℝ} (u : 1581139 ≤ R) (h : R*Row.large.cosine ≤ r*M) :
    500000 ≤ M := by
  apply (mul_le_mul_iff_right₀ root_pos).mp
  norm_num [Row.cosine,Row.rho] at h
  linarith only [u,h,root_bounds.2]

namespace Cone
variable {j : Row} {M R : ℝ}

theorem project_sq (a : Cone j M R) : R^2*j.cosine^2 ≤ 10*M^2 := by
  rw [← mul_pow,← square,← mul_pow]
  exact pow_le_pow_left₀ (mul_pos a.posR j.cosine_pos).le a.projection 2

theorem cap (a : Cone j M R) : R^2-10*M^2 ≤ R^2*j.rho^2 := by
  have h := a.project_sq
  unfold Row.cosine at h
  linarith only [h,sq_nonneg (R*j.rho^2)]

theorem spread (a : Cone j M R) : R^2-10*M^2 < j.v*M^2 := by
  apply a.cap.trans_lt
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos j.cosine_pos)).mp
  linarith only [mul_le_mul_of_nonneg_right a.project_sq (sq_nonneg j.rho),
    mul_lt_mul_of_pos_right j.parameters.2.2.2 (sq_pos_of_pos a.posM)]

theorem scale (a : Cone j M R) (u : 0.9 ≤ R^2-10*M^2) : j.mean ≤ M := by
  cases j with
  | large => exact a.threshold rfl
  | all =>
    have h := mul_le_mul_of_nonneg_right (u.trans a.cap) (sq_nonneg Row.all.cosine)
    have l := mul_le_mul_of_nonneg_right a.project_sq (sq_nonneg Row.all.rho)
    norm_num [Row.cosine,Row.rho,Row.mean] at h l ⊢
    nlinarith only [h,l,a.posM]
end Cone
end

section
/-! A sharp radial error from the variance on a closed cap -/
namespace Cone
variable {j : Row} {M R d : ℝ}

theorem radial (a : Cone j M R) (u : 0 ≤ R^2-10*M^2) :
    r*M ≤ R ∧ R ≤ r*M + j.v*M/(2*3.16227766016) := by
  have g : r^2*M^2 = 10*M^2 := by rw [square]
  have z : 0 < r*M := mul_pos root_pos a.posM
  have l : r*M ≤ R := by nlinarith only [g,a.posR,u,z]
  refine ⟨l,?_⟩
  have B := mul_lt_mul_of_pos_right root_bounds.1 a.posM
  have t : (2*3.16227766016)*M ≤ R+r*M := by linarith only [B,l]
  have step := mul_le_mul_of_nonneg_left t (sub_nonneg.mpr l)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num : (0:ℝ) < 2*3.16227766016)]
  apply (mul_le_mul_iff_left₀ a.posM).mp
  linarith only [g,a.spread,step]

theorem degree (a : Cone j M R) (u : 0 ≤ R^2-10*M^2)
    (l : R ≤ d) (w : d ≤ R+r-3) :
    3.16227766016*M ≤ d ∧ d ≤ 3.16227766017*M+0.163+j.v*M/(2*3.16227766016) := by
  obtain ⟨x,y⟩ := a.radial u
  exact ⟨le_trans (mul_le_mul_of_nonneg_right root_bounds.1.le a.posM.le) (x.trans l),
    by linarith only [w,y,root_bounds.2,mul_lt_mul_of_pos_right root_bounds.2 a.posM]⟩

theorem euler (a : Cone j M R) (u : 0.9 ≤ R^2-10*M^2)
    (l : R ≤ d) (w : d ≤ R+r-3) :
    |(d^2-R^2+3*d-10*M)/2| ≤ 0.258*M := by
  obtain ⟨x,y⟩ := a.degree (by linarith only [u]) l w
  have m : 99999 ≤ M := by
    have h := a.scale u
    cases j <;> norm_num [Row.mean] at h <;> linarith only [h]
  have bd : d ≤ 3.162281*M := by
    norm_num at y
    linarith only [m,y,mul_le_mul_of_nonneg_right j.parameters.2.2.1 a.posM.le]
  have inc : d-R ≤ 0.16228 := by linarith only [w,root_bounds.2]
  have p : 0 ≤ d+R := by linarith only [a.posR,l]
  rw [abs_le]
  constructor
  · linarith only [x,m,mul_nonneg (sub_nonneg.mpr l) p]
  linarith only [mul_le_mul_of_nonneg_right inc p,bd,l,m]
end Cone
end

end
end EPI.Mixed.Effective
