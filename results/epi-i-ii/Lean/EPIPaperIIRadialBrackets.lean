import EPIPaperIIRadialFourSecants

/-! A nearby cut in the prescribed residue class. -/

namespace BiranII.RadialCuts
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail (root_bounds)
variable {r d t b e g x y z : ℝ}

section
/-! A nearest interior mass on any positive odd multiple of nine. -/
def mesh (P : ℕ → ℝ) (n : ℕ) :=
  ∀ i k : ℕ, i ≤ k → k ≤ n → k ≤ i+18 → P k-P i ≤ 18.004

theorem grid {P : ℕ → ℝ} {i n : ℕ} (hp : mesh P n)
    (hi : i ≤ n) (hl : 18.004 < t-P i) (hu : 18.004 < P n-t) :
    ∃ k, i < k ∧ k < n ∧ k%18 = (i+9)%18 ∧ |P k-t| ≤ 9.002 := by
  classical
  have ha : i+18 < n := by
    by_contra! h
    linarith [hp i n hi le_rfl h]
  let A := (Icc (i+1) n).filter (fun k => k%18 = (i+9)%18 ∧ P k ≤ t)
  have hm : i+9 ∈ A := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,rfl,?_⟩
    linarith [hp i (i+9) (by omega) (by omega) (by omega)]
  have hn : A.Nonempty := ⟨_,hm⟩
  let a := A.max' hn
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp (max'_mem A hn)
  change a ∈ Icc (i+1) n at h1
  change a%18 = (i+9)%18 at h2
  change P a ≤ t at h3
  have hb := mem_Icc.mp h1
  have hc : a+18 < n := by
    by_contra! h
    linarith [hp a n hb.2 le_rfl h]
  have hd : (a+18)%18 = (i+9)%18 := by omega
  have he : t < P (a+18) := by
    by_contra! h
    have hl' : a+18 ∈ A :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hc.le⟩,hd,h⟩
    have hz : a+18 ≤ a := le_max' A _ hl'
    omega
  have hg := hp a (a+18) (by omega) hc.le le_rfl
  by_cases hs : t-P a ≤ 9.002
  · exact ⟨a,by omega,by omega,h2,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact ⟨a+18,by omega,hc,hd,abs_le.mpr ⟨by linarith,by linarith⟩⟩
end

section
/-! Passing from mesh size in area to a shrinking error in radius. -/
theorem separated (hx : 9999 ≤ x) (hy : x+2.16 < y) :
    18.004 < y^2-x^2 := by
  nlinarith [sq_nonneg (y-x),mul_lt_mul_of_pos_right hy (by linarith : 0 < x)]

theorem shrink (hd : 9999 ≤ d) (ht : d+2.16 < t) (hx : 0 ≤ x)
    (hm : |x^2-t^2| ≤ 9.002) :
    |x-t| ≤ 9.002/d/2 := by
  have hp : 0 < d := by linarith
  have hu : d < x := by
    nlinarith [(abs_le.mp hm).1,separated hd ht]
  have hv := mul_le_mul_of_nonneg_left (show 2*d ≤ x+t by linarith) (abs_nonneg (x-t))
  have he : |x-t| * (x+t) ≤ 9.002 := by
    rw [show x^2-t^2 = (x-t)*(x+t) by ring,abs_mul,
      abs_of_nonneg (show 0 ≤ x+t by linarith)] at hm
    exact hm
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ hp]
  linarith

theorem grid_radius {R : ℕ → ℝ} {i n j : ℕ}
    (hp : mesh (fun k => (R k)^2) n) (hr : ∀ k ≤ n, 0 ≤ R k)
    (hi : i ≤ n) (hd : 9999+2.16*j ≤ R i)
    (hl : R i+2.16 < t) (hu : t+2.16 < R n) :
    ∃ k, i < k ∧ k < n ∧ k%18 = (i+9)%18 ∧ |R k-t| ≤ loss j/2 := by
  have hb : 9999 ≤ 9999+2.16*(j:ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨k,hk,he,ho,hm⟩ := grid hp hi (separated (hb.trans hd) hl)
    (separated (by linarith) hu)
  exact ⟨k,hk,he,ho,shrink hb (by linarith) (hr k he.le) hm⟩
end

section
/-! Correct one radial error on the permitted mesh, controlling the new remaining error. -/
def step := EPI.Tail.r-1

theorem step_gap : 2.16 + 2*width < step := by
  unfold step width
  linarith [root_bounds.1]

theorem floor_next {j : ℕ} (hx : 9999+2.16*j ≤ x)
    (hy : |y-x-step| ≤ width) : 9999+2.16*(↑(j+1 : ℕ) : ℝ) ≤ y := by
  push_cast
  have h := step_gap
  unfold width at *
  linarith [(abs_le.mp hy).1]

def debt (R : ℕ → ℝ) (n h i j : ℕ) := R n-R i-↑(h-j)*step

theorem interior {R : ℕ → ℝ} {i n j h : ℕ}
    (hp : mesh (fun k => (R k)^2) n) (hr : ∀ k ≤ n, 0 ≤ R k)
    (hi : i ≤ n) (hd : 9999+2.16*j ≤ R i)
    (hh : 6416 ≤ h) (hj : j+2 ≤ h)
    (he : |debt R n h i j| ≤ limitAt j) :
    ∃ k, i < k ∧ k < n ∧ k%18 = (i+9)%18 ∧
      |R k-R i-step| ≤ width ∧ |debt R n h k (j+1)| ≤ limitAt (j+1) := by
  let a := debt R n h i j
  let u := adjust width (loss j) a
  have hx : |u| ≤ width := by
    have hb : loss j ≤ width := (loss_bound j).le
    exact (adjust_bounds hb (loss_pos j).le).trans (by linarith [loss_pos j])
  have hu : R n-R i = ↑(h-j)*step + a := by unfold a debt; ring
  have hg : (17 ≤ h-j ∧ |a| ≤ step) ∨ (2 ≤ h-j ∧ |a| ≤ width) := by
    by_cases hs : j < 6400
    · exact .inl ⟨by omega,he.trans (first_steps _)⟩
    exact .inr ⟨by omega,he.trans (last_steps (by omega)).le⟩
  have wb : 0 ≤ width := by unfold width; norm_num
  obtain ⟨hl,hu'⟩ := brackets step_gap wb hx hu hg
  obtain ⟨k,hk,hn,hm,ha⟩ := grid_radius hp hr hi hd hl hu'
  have ht : |(R k-R i-step)-u| ≤ loss j/2 := by
    rw [show R k-R i-step-u = R k-(R i+step+u) by ring]
    exact ha
  obtain ⟨hb,hc⟩ := stay he ht
  refine ⟨k,hk,hn,hm,hb,?_⟩
  have heq : debt R n h k (j+1) = debt R n h i j-(R k-R i-step) := by
    unfold debt
    rw [show h-j = (h-(j+1))+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  rw [heq]
  exact hc
end

end
end BiranII.RadialCuts
