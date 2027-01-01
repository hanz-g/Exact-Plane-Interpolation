import EPIPaperIIUpperTailTransfer
import EPI.NineGrowth

/-! Pass from the upper-tail test at D=1 to all plane degrees for arbitrary distortion. -/

namespace BiranII.UpperTail
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {x w m : ι → ℝ} {C L D a t : ℝ}

section
/-! After k=100 the same quadratic coefficient works at every larger distortion. -/
def base : ℝ := 4*10^58

theorem base_pos : 0 < base := by unfold base; positivity

theorem reduced (n : ℕ) : 4*base*(↑(100+n : ℕ):ℝ) ≤ 40*((2:ℝ)^(99+n))^2 := by
  induction n with
  | zero => norm_num [base]
  | succ n ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) (99+n)]
    have ht : 1 ≤ (↑(100+n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 100+n by omega)
    linarith only [ih,mul_le_mul_of_nonneg_left ht base_pos.le,base_pos]

theorem hundred {k : ℕ} (h : 100 ≤ k) (hl : (2:ℝ)^(k-1) < D) (hd : 1 ≤ D) :
    base*D^2+base*(1+4*base*k) ≤ 100*base*D^2 := by
  have he := reduced (k-100)
  rw [show 100+(k-100)=k by omega,show 99+(k-100)=k-1 by omega] at he
  have hz : (0:ℝ) ≤ 2^(k-1) := by positivity
  have hq := pow_le_pow_left₀ hz hl.le 2
  have ht : 4*base*k ≤ 40*D^2 := by linarith only [he,hq]
  have hb : 1+4*base*k ≤ 99*D^2 := by
    linarith only [ht,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hd 2]
  linarith only [mul_le_mul_of_nonneg_left hb base_pos.le]

theorem after_hundred {k : ℕ} (h : 100 ≤ k) (hd : 1 ≤ D)
    (hl : (2:ℝ)^(k-1) < D) (hu : D ≤ 2^k)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, w i ≤ m i) (hb : ∀ i, m i ≤ D*w i)
    (hp : passes w (100*base*D^2)) : passes m base :=
  transfer base_pos (by linarith) hu (hundred h hl hd) hw ha hb hp
end

section
/-! Apply the real transfer lemma to every plane degree on a single nonempty principal open. -/
open EPI.Blocks EPIShared.ActualAtSitesMatrix

def criterion (ι : Type*) [Fintype ι] (D L : ℝ) :=
  ∀ (w : ι → ℝ), (∀ i, 0 < w i) → passes w L →
    ∀ n : ι → ℕ, (∀ i, w i ≤ n i) → (∀ i, (n i : ℝ) ≤ D*w i) → ExactAll n

theorem at_one {n : ι → ℕ} (test : criterion ι 1 C)
    (hn : ∀ i, 0 < (n i:ℝ)) (hp : passes (fun i => (n i:ℝ)) C) : ExactAll n :=
  test _ hn hp n (fun _ => le_rfl) (fun _ => (one_mul _).ge)

theorem from_one (hc : 0 < C) (hd : 1 ≤ D) (test : criterion ι 1 C) :
    criterion ι D ((2*C+4*C^2)*D^2) := by
  intro w hw hp n hl hu
  exact at_one test (fun i => (hw i).trans_le (hl i))
    (quadratic_bound (m := fun i => (n i:ℝ)) hc hd hw hl hu hp)

theorem scaled_open {K : Type*} [Field K] [CharZero K] {n : ι → ℕ}
    (test : criterion ι D C) (hw : ∀ i, 0 < w i) (hp : passes w C)
    (ha : 0 < a) (hl : ∀ i, a*w i ≤ n i) (hu : ∀ i, (n i:ℝ) ≤ D*(a*w i)) :
    principalGood fun p : ι → K × K => Function.Injective p ∧ ∀ d, planeExact n p d :=
  (test _ (fun i => mul_pos ha (hw i)) (scale ha hp) n hl hu).open_set K

theorem bounded_ratio {K : Type*} [Field K] [CharZero K] {n : ι → ℕ}
    (test : criterion ι D C) (hc : C ≤ Fintype.card ι) (ha : 0 < a)
    (hl : ∀ i, a ≤ n i) (hu : ∀ i, (n i:ℝ) ≤ D*a) :
    principalGood fun p : ι → K × K => Function.Injective p ∧ ∀ d, planeExact n p d :=
  (test (fun _ => a) (fun _ => ha) (equal_reference hc) n hl hu).open_set K
end

section
/-! Only counts with up to 99 dyadic levels are needed as input to the quadratic bound. -/
open EPI.Blocks

def finiteTests (ι : Type*) [Fintype ι] :=
  ∀ (Y : ℝ) (k : ℕ), 1 ≤ Y → Y ≤ 2^k → k ≤ 99 →
    criterion ι Y (↑(1+k : ℕ)*base*Y^2)

theorem finite_one (test : finiteTests ι) : criterion ι 1 base := by
  have h := test 1 0 le_rfl (by norm_num) (by norm_num)
  simpa only [Nat.add_zero,Nat.cast_one,one_mul,one_pow,mul_one] using h

theorem clipped {k : ℕ} (test : finiteTests ι)
    (hd : 1 ≤ D) (hh : D ≤ 2^k) (hl : k ≠ 0 → (2:ℝ)^(k-1) < D) :
    criterion ι D (↑(min (1+k) 100 : ℕ)*base*D^2) := by
  by_cases he : k ≤ 99
  · rw [min_eq_left (by omega)]
    exact test D k hd hh he
  rw [min_eq_right (by omega),Nat.cast_ofNat]
  intro w hw hp n ha hb
  exact at_one (finite_one test) (fun i => (hw i).trans_le (ha i))
    (after_hundred (m := fun i => (n i:ℝ)) (by omega) hd (hl (by omega)) hh hw ha hb hp)

theorem all_distortions (test : finiteTests ι) (hd : 1 ≤ D) :
    criterion ι D (100*base*D^2) := by
  have h : ∃ k : ℕ, D ≤ 2^k := (pow_unbounded_of_one_lt D
    (by norm_num : (1:ℝ) < 2)).imp (fun _ hk => hk.le)
  let k := Nat.find h
  have he : k ≠ 0 → (2:ℝ)^(k-1) < D := by
    intro hx
    exact lt_of_not_ge (Nat.find_min h (show k-1 < k by omega))
  have hu := clipped test hd (Nat.find_spec h) he
  intro w hw hp
  apply hu w hw
  have hb := base_pos
  refine passes_mono hp ?_ ?_
  · have hm : 0 < min (1+k) 100 := by omega
    have h₀ : 0 < D := by linarith
    change 0 < (↑(min (1+k) 100):ℝ)*base*D^2
    positivity
  have ht : (↑(min (1+k) 100):ℝ) ≤ 100 := by
    exact_mod_cast min_le_right (1+k) 100
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hb.le) (sq_nonneg _)
end

end
end BiranII.UpperTail
