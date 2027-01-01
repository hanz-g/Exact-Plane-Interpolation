import EPIPaperIIRadialBrackets

/-! Parity, the final cut, and successive trapezoid widths on a balanced list. -/

namespace BiranII.RadialCuts
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail (root_bounds)
variable {r d t b e g x y z : ℝ}

section
/-! Choose the number of radial steps with a prescribed parity. -/
theorem near_mult {a : ℕ} (ha : a ≤ 1) (hd : 13873.5 ≤ d) :
    ∃ h : ℕ, 6416 ≤ h ∧ h%2 = a ∧ |d-h*step| ≤ step := by
  have hp : 0 < step := by unfold step; linarith [root_bounds.1]
  have hx : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  let z := (d/step+1-a)/2
  have hz : 0 ≤ z := by
    have hb : 0 ≤ d/step := div_nonneg (by linarith) hp.le
    unfold z
    linarith
  let k : ℕ := ⌊z⌋₊
  have hl : (k:ℝ) ≤ z := Nat.floor_le hz
  have hu : z < k+1 := Nat.lt_floor_add_one _
  have h₁ : (↑(2*k+a : ℕ) : ℝ)-1 ≤ d/step := by
    push_cast
    unfold z at hl
    linarith
  have h₂ : d/step < (↑(2*k+a : ℕ) : ℝ)+1 := by
    push_cast
    unfold z at hu
    linarith
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  refine ⟨2*k+a,?_,by omega,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_contra! hlow
  have hk : (↑(2*k+a : ℕ) : ℝ) ≤ 6415 := by exact_mod_cast (show 2*k+a ≤ 6415 by omega)
  have hc : step ≤ 2.16228 := by unfold step; linarith [root_bounds.2]
  linarith [mul_le_mul_of_nonneg_right hk hp.le]

theorem with_residue {n p : ℕ} (hn : n%9 = p%9) (hd : 13873.5 ≤ d) :
    ∃ h : ℕ, 6416 ≤ h ∧ n%18 = (p+9*h)%18 ∧ |d-h*step| ≤ step := by
  by_cases ha : n%18 = p%18
  · obtain ⟨h,hb,hc,he⟩ := near_mult (a := 0) (by omega) hd
    exact ⟨h,hb,by omega,he⟩
  obtain ⟨h,hb,hc,he⟩ := near_mult (a := 1) le_rfl hd
  exact ⟨h,hb,by omega,he⟩
end

section
/-! Trace all the permitted cuts while preserving the initial segment and controlling the debt. -/
def traced (R : ℕ → ℝ) (p j : ℕ) (f : ℕ → ℕ) :=
  f 0 = p ∧ ∀ a < j, f a < f (a+1) ∧ f (a+1)%18 = (p+9*(a+1))%18 ∧
      |R (f (a+1))-R (f a)-step| ≤ width

theorem residue {R : ℕ → ℝ} {p j : ℕ} {f : ℕ → ℕ}
    (ht : traced R p j f) : f j%18 = (p+9*j)%18 := by
  cases j with
  | zero => simp [ht.1]
  | succ k => exact (ht.2 k (Nat.lt_succ_self k)).2.1

theorem extend {R : ℕ → ℝ} {p j k : ℕ} {f : ℕ → ℕ}
    (ht : traced R p j f) (hk : f j < k) (he : k%18 = (f j+9)%18)
    (hw : |R k-R (f j)-step| ≤ width) :
    ∃ F, traced R p (j+1) F ∧ F (j+1) = k := by
  let F (a : ℕ) := if a ≤ j then f a else k
  have hf (a : ℕ) (ha : a ≤ j) : F a = f a := by simp [F,ha]
  have h1 : F (j+1) = k := by simp [F]
  refine ⟨F,⟨(hf _ (Nat.zero_le _)).trans ht.1,?_⟩,h1⟩
  intro a ha
  by_cases h : a = j
  · subst a
    rw [h1,hf _ le_rfl]
    have hu := residue ht
    exact ⟨hk,by omega,hw⟩
  rw [hf _ (by omega),hf _ (by omega)]
  exact ht.2 a (by omega)

theorem trace_to {R : ℕ → ℝ} {p n h : ℕ}
    (hp : mesh (fun k => (R k)^2) n) (hr : ∀ k ≤ n, 0 ≤ R k)
    (hi : p ≤ n) (hd : 9999 ≤ R p) (hh : 6416 ≤ h)
    (he : |R n-R p-h*step| ≤ step) (j : ℕ) (hj : j < h) :
    ∃ f, traced R p j f ∧ f j ≤ n ∧ 9999+2.16*j ≤ R (f j) ∧
      |debt R n h (f j) j| ≤ limitAt j := by
  induction j with
  | zero =>
    refine ⟨fun _ => p,⟨rfl,fun a ha => False.elim (by omega)⟩,hi,?_,?_⟩
    · simpa only [Nat.cast_zero,mul_zero,add_zero] using hd
    rw [debt,Nat.sub_zero,parity_start]
    exact he
  | succ j ih =>
    obtain ⟨f,ht,hn,hb,hx⟩ := ih (by omega)
    obtain ⟨k,hk,hk',ha,hw,hy⟩ := interior hp hr hn hb hh (by omega) hx
    obtain ⟨F,hu,hv⟩ := extend ht hk ha hw
    refine ⟨F,hu,?_⟩
    rw [hv]
    exact ⟨hk'.le,floor_next hb hw,hy⟩
end

section
/-! A final exact cut: all interval sizes are positive odd multiples of nine. -/
theorem radial_trace {R : ℕ → ℝ} {p n : ℕ}
    (hp : mesh (fun k => (R k)^2) n) (hr : ∀ k ≤ n, 0 ≤ R k)
    (hi : p ≤ n) (hd : 9999 ≤ R p) (hn : n%9 = p%9)
    (hw : 13873.5 ≤ R n-R p) :
    ∃ h f, 6416 ≤ h ∧ traced R p h f ∧ f h = n := by
  obtain ⟨h,hh,he,hx⟩ := with_residue hn hw
  cases h with
  | zero => omega
  | succ j =>
    obtain ⟨f,ht,ha,_,hb⟩ := trace_to hp hr hi hd hh hx j (Nat.lt_succ_self _)
    rw [last_steps (by omega),debt,show j+1-j=1 by omega,Nat.cast_one,one_mul] at hb
    have hs : f j < n := by
      by_contra! hm
      have hz := Nat.le_antisymm ha hm
      rw [hz,sub_self] at hb
      have hgap := step_gap
      unfold width at *
      linarith [(abs_le.mp hb).1]
    have hu := residue ht
    obtain ⟨F,hF,hv⟩ := extend ht hs (by omega) hb
    exact ⟨j+1,F,hh,hF,hv⟩

theorem intervals {R : ℕ → ℝ} {p h : ℕ} {f : ℕ → ℕ} (ht : traced R p h f)
    (j : ℕ) (hj : j < h) :
    (∃ k : ℕ, f (j+1) = f j + 9*(2*k+1)) ∧
    |R (f (j+1))-R (f j)-(EPI.Tail.r-1)| ≤ 0.00091 := by
  obtain ⟨hb,he,hw⟩ := ht.2 _ hj
  have hr : f j%18 = (p+9*j)%18 :=
    residue (j := j) ⟨ht.1,fun i hi => ht.2 i (by omega)⟩
  exact ⟨⟨(f (j+1)-f j)/18,by omega⟩,hw⟩

theorem exists_cuts {R : ℕ → ℝ} {p n : ℕ}
    (hp : mesh (fun k => (R k)^2) n) (hr : ∀ k ≤ n, 0 ≤ R k)
    (hi : p ≤ n) (hd : 9999 ≤ R p) (hn : n%9 = p%9)
    (hw : 13873.5 ≤ R n-R p) :
    ∃ (h : ℕ) (f : ℕ → ℕ), 6416 ≤ h ∧ f 0 = p ∧ f h = n ∧
      ∀ j < h, (∃ k : ℕ, f (j+1) = f j + 9*(2*k+1)) ∧
        |R (f (j+1))-R (f j)-(EPI.Tail.r-1)| ≤ 0.00091 := by
  obtain ⟨h,f,hh,ht,hf⟩ := radial_trace hp hr hi hd hn hw
  exact ⟨h,f,hh,ht.1,hf,intervals ht⟩
end

section
/-! The explicit ordinary count, including the initial triangle of size 10^8. -/
def balanced (P : ℕ → ℝ) (n : ℕ) :=
  ∀ i k : ℕ, i ≤ k → k ≤ n → |P k-P i-((k:ℝ)-i)| ≤ 0.00011

theorem on_mesh {P : ℕ → ℝ} {n : ℕ} (hb : balanced P n)
    (hp : ∀ k ≤ n, 0 ≤ P k) :
    mesh (fun k => (√(P k))^2) n := by
  intro i k hi hk he
  have ha := (abs_le.mp (hb i k hi hk)).2
  have hu : (k:ℝ) ≤ (i:ℝ)+18 := by exact_mod_cast he
  change (√(P k))^2 - (√(P i))^2 ≤ 18.004
  rw [Real.sq_sqrt (hp _ hk),Real.sq_sqrt (hp _ (hi.trans hk))]
  linarith

theorem cumulative {P : ℕ → ℝ} {n : ℕ} (hb : balanced P n)
    (hp : ∀ k ≤ n, 0 ≤ P k) (hz : P 0 = 0) (he : P n = n)
    (hc : 570000000 ≤ n) (hn : n%9 = 1) :
    ∃ (h : ℕ) (f : ℕ → ℕ), 6416 ≤ h ∧ f 0 = 100000000 ∧ f h = n ∧
      ∀ j < h, (∃ k : ℕ, f (j+1) = f j + 9*(2*k+1)) ∧
        |√(P (f (j+1)))-√(P (f j))-(EPI.Tail.r-1)| ≤ 0.00091 := by
  have hi : 100000000 ≤ n := by omega
  have ha := hb 0 100000000 (Nat.zero_le _) hi
  rw [hz,sub_zero,Nat.cast_zero,sub_zero,Nat.cast_ofNat,abs_le] at ha
  have h₁ : 9999 ≤ √(P 100000000) := by
    nlinarith [Real.sq_sqrt (hp _ hi),Real.sqrt_nonneg (P 100000000)]
  have h₂ : √(P 100000000) ≤ 10001 := by
    nlinarith [Real.sq_sqrt (hp _ hi)]
  have h₃ : 23874.5 ≤ √(P n) := by
    have hnr : (570000000:ℝ) ≤ n := by exact_mod_cast hc
    nlinarith [Real.sq_sqrt (hp n le_rfl),Real.sqrt_nonneg (P n)]
  exact exists_cuts (on_mesh hb hp) (fun k _ => Real.sqrt_nonneg _) hi h₁ hn (by linarith)
end

end
end BiranII.RadialCuts
