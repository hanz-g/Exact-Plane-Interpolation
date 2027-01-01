import EPIPaperIIChordSeedCaps
import EPI.FiniteCopies
import BiranIISingleton

/-! Ten independent orders, their squared deviations, and simultaneous replacement. -/

namespace BiranII.Chord
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]
variable {K : Type*} [Field K] [CharZero K]

section
/-! Simultaneous ten-point replacement. The starting degree can be zero. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

theorem branches {n : ι → Fin 10 → ℕ}
    (hi : ∀ i, ExactAll (n i))
    (ho : ∀ (k j : ι → ℕ), (∀ i, critical (jetLength (n i)) (k i)) →
      (∀ i, j i = k i ∨ j i = k i + 1) → ExactAll j) :
    ExactAll (allOrders (J := fun _ => Fin 10) n) := by
  classical
  choose k hk using fun i => critical_exists (jetLength (n i))
  intro d
  rw [← genericExact_iff_primeTest (K := ℚ)]
  refine prime_blocks id k (J := fun _ => Fin 10) n d ℚ hk
    (fun i => ⟨hi i _,fun _ => hi i _⟩) (fun i j h => by rw [show i = j from h]) ?_
  intro s _
  refine ho k _ hk ?_ d
  intro i
  unfold raised
  split <;> simp

theorem regroup (e : (Σ _ : α, Fin 10) ≃ ι) (n : ι → ℕ)
    (hi : ∀ i, ExactAll (fun j => n (e ⟨i,j⟩)))
    (ho : ∀ (k j : α → ℕ), (∀ i, critical (jetLength (fun l => n (e ⟨i,l⟩))) (k i)) →
      (∀ i, j i = k i ∨ j i = k i + 1) → ExactAll j) : ExactAll n := by
  have hz : ExactAll (n ∘ e) := branches (n := fun i l => n (e ⟨i,l⟩)) hi ho
  have h := hz.rename e.symm
  rwa [Function.comp_assoc,e.self_comp_symm,Function.comp_id] at h

theorem one_mark {n : ι → ℕ} (h : Fintype.card ι = 1) : ExactAll n := by
  let e : ι ≃ Unit := Fintype.equivOfCardEq (by simp [h])
  have hv : ExactAll (n ∘ e.symm) := fun d =>
    (genericExact_iff_primeTest _ _).mp (singleton_exact ℚ _ d)
  have g := hv.rename e
  rwa [Function.comp_assoc,e.symm_comp_self,Function.comp_id] at g
end

section
/-! Angle and scale estimates from an arbitrary common reference value. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

open EPI.Directional

theorem const_radius (h : 0 ≤ B) :
    radius (fun _ : Fin 10 => B) = EPI.Tail.r * B := by
  have hp : 0 ≤ EPI.Tail.r := by linarith [root_bounds.1]
  apply (sq_eq_sq₀ (radius_nonneg _) (mul_nonneg hp h)).mp
  rw [radius_sq,mul_pow,EPI.Tail.square]
  simp

theorem constant_direction (h : 0 < B) :
    unitOrder (fun _ : Fin 10 => B) = equalUnit := by
  have hp : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  funext i
  rw [unitOrder,const_radius h.le]
  change B / (EPI.Tail.r*B) = 1/EPI.Tail.r
  field_simp

theorem mass_lower (m : Fin 10 → ℕ) : EPI.Tail.r * average m ≤ radius (realOrders m) := by
  have hp : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq,EPI.Tail.square]
  have h := sum_le_radius m
  rw [Fintype.card_fin] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold average
  change (∑ i, (m i:ℝ)) ≤ EPI.Tail.r*radius (realOrders m) at h
  linarith

theorem deviations {c : ℝ} (p : ∀ i, 0 < m i) (hc : 0 < c) :
    10*average m*c*angle m^2 ≤ ∑ i, ((m i:ℝ)-c)^2 := by
  have hp : 0 < EPI.Tail.r := by linarith [root_bounds.1]
  have he := radial (orders_radius m p)
    (show 0 < radius (fun _ : Fin 10 => c) by rw [const_radius hc.le];positivity)
  rw [const_radius hc.le,constant_direction hc,radius_sq] at he
  have hu : 10*average m*c ≤ radius (realOrders m)*(EPI.Tail.r*c) := by
    calc
      _ = EPI.Tail.r*average m*(EPI.Tail.r*c) := by
        rw [← EPI.Tail.square];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mass_lower m) (by positivity)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq he.symm
end

section
/-! An explicitly rounded sum of squared deviations certifies all plane systems. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Mixed.Effective (Row)
open EPI.Tail (root_bounds)
variable {m : Fin 10 → ℕ} {B : ℝ}

theorem deviation_cap {c : ℝ} (p : ∀ i, 0 < m i) (hB : 0 < B)
    (hM : 500000 ≤ average m) (hm : 0.999*B ≤ average m) (hc : 0.999*B ≤ c)
    (hV : ∑ i, ((m i:ℝ)-c)^2 ≤ 0.0000018*B^2) : InCap .large m := by
  have hp : 0 < 0.999*B := by positivity
  refine ⟨p,?_,fun _ => .inl hM⟩
  have h := (deviations p (hp.trans_le hc)).trans hV
  have hu : 10*(0.999*B)*(0.999*B) ≤ 10*average m*c :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hc hp.le
      (mul_nonneg (by norm_num) (hp.trans_le hm).le)
  have ht := (mul_le_mul_of_nonneg_right hu (sq_nonneg (angle m))).trans h
  change angle m ≤ 0.000425
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
  linarith [sq_nonneg B]

theorem exact_block (C : MixedStrip .large) (E : EPI.Ten.Nagata.StripUpper)
    (hm : InCap .large m) : ExactAll m := by
  intro d
  cases d with
  | zero => exact zero_test _
  | succ d => exact (C.complete (EPI.Ten.Nagata.strip_iff_all.mp E) hm d).2

theorem mean_lower {z : ℝ} (h : ∀ i, z ≤ (m i:ℝ)) : z ≤ average m := by
  have g := sum_le_sum (s := univ) (f := fun _ => z) (g := fun i => (m i:ℝ)) (fun i _ => h i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at g
  unfold average
  linarith

theorem uniform_cap (hB : 500213 ≤ B)
    (hm : ∀ i, |(m i:ℝ)-B| ≤ 0.000424*B) : InCap .large m := by
  have hL (i) : 0.999576*B ≤ (m i:ℝ) := by linarith [(abs_le.mp (hm i)).1]
  have h := mean_lower hL
  have hp (i) : 0 < m i := (Nat.cast_pos (α := ℝ)).mp (by linarith [hL i])
  refine deviation_cap (B := B) (c := B) hp (by linarith) (by linarith) (by linarith) (by linarith) ?_
  have hi (i : Fin 10) : ((m i:ℝ)-B)^2 ≤ (0.000424*B)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm i) 2
  apply (sum_le_sum (s := univ) (fun i _ => hi i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith [sq_nonneg B]
end

end
end BiranII.Chord
