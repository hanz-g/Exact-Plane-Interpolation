import EPIPaperIIUpperTailSharpOrder
import EPIPaperIShiftContact

/-! A conclusive quadratic obstruction from two heavy points over any field and any marking. -/

namespace BiranII.UpperTail
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {x w m : ι → ℝ} {C L D a t : ℝ}

section
/-! A single line gives a strict defect, over every field and for every marking. -/
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix EPI.Blocks

def twoHeavy (k u s : ℕ) : Fin 2 ⊕ Fin k → ℕ := Sum.elim (fun _ => u) (fun _ => s)

theorem length_heavy (k u s : ℕ) :
    2*jetLength (twoHeavy k u s) = 2*(u*(u+1))+k*(s*(s+1)) := by
  rw [jet_double,Fintype.sum_sum_type]
  simp [twoHeavy]

theorem line_positive {k : ℕ} {K : Type*} [Field K] (p : Fin 2 ⊕ Fin k → K × K) :
    0 < planeDim (twoHeavy k 1 0) p (1+1) := by
  have he := length_heavy k 1 0
  have ht := tri_double (1+1)
  apply lt_of_lt_of_le _ (space_lower _ _ _)
  omega

theorem residual_positive {k u s : ℕ} (hu : 1 ≤ u)
    (hs : k*(s*(s+1)) < 2*u^2) :
    jetLength (twoHeavy k u s) < tri (2*u-1+1) := by
  rw [show 2*u-1+1 = 2*u by omega]
  nlinarith [length_heavy k u s,tri_double (2*u)]

theorem line_defect {k u s : ℕ} {K : Type*} [Field K] (p : Fin 2 ⊕ Fin k → K × K)
    (hu : 1 ≤ u) (hs : k*(s*(s+1)) < 2*u^2) :
    ¬planeExact (twoHeavy k (u+1) s) p (2*u+1) := by
  intro hp
  have ha : twoHeavy k (u+1) s = fun i => twoHeavy k u s i + 1*twoHeavy k 1 0 i := by
    funext i
    cases i <;> simp [twoHeavy]
  rw [ha,show 2*u+1=(2*u-1)+1*1+1 by omega] at hp
  have h := translated_contact (line_positive p) (residual_positive hu hs) (by decide) hp
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp [twoHeavy] at h
  omega
end

section
/-! Explicit counterexamples at every sufficiently large integral scale for k<2D². -/
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix EPI.Blocks

theorem floor_example {k s : ℕ} (hd : 1 ≤ D) (hs : 2 ≤ s)
    (hbig : 8*D+k < (2*D^2-k)*s) :
    ∃ u : ℕ, 1 ≤ u ∧ s ≤ u+1 ∧ u+1 = ⌊D*(s:ℝ)⌋₊ ∧
      (↑(u+1 : ℕ):ℝ) ≤ D*s ∧ k*(s*(s+1)) < 2*u^2 := by
  have h : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (s:ℝ) ≤ D*s := le_mul_of_one_le_left (by positivity) hd
  let a : ℕ := ⌊D*(s:ℝ)⌋₊
  have ha : s ≤ a := Nat.le_floor hp
  have he : a-1+1 = a := by omega
  refine ⟨a-1,by omega,by omega,he,?_,?_⟩
  · rw [he]
    exact Nat.floor_le (by linarith)
  have h₁ : D*s-2 ≤ (↑(a-1):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    have ht : D*s < (a:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h₂ := pow_le_pow_left₀ (by linarith) h₁ 2
  have h₃ := mul_lt_mul_of_pos_right hbig (show (0:ℝ) < s by linarith)
  have h₄ : (k:ℝ)*(s*(s+1:ℝ)) < 2*(↑(a-1):ℝ)^2 := by
    linarith only [h₂,h₃]
  exact_mod_cast h₄

theorem bad_scale {k s : ℕ} (hd : 1 ≤ D) (hs : 2 ≤ s)
    (hbig : 8*D+k < (2*D^2-k)*s) :
    ∃ u : ℕ, s ≤ u+1 ∧ u+1 = ⌊D*(s:ℝ)⌋₊ ∧ (↑(u+1 : ℕ):ℝ) ≤ D*s ∧
      ¬ExactAll (twoHeavy k (u+1) s) := by
  obtain ⟨u,hu,hl,he,hb,h⟩ := floor_example hd hs hbig
  refine ⟨u,hl,he,hb,?_⟩
  intro ht
  obtain ⟨p,hp,v,_,hx⟩ := ht (2*u+1)
  exact line_defect v hu h hx
end

section
/-! The universal count must exceed ⌈2D²⌉+1, even for equal references. -/
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix EPI.Blocks

theorem row_lower {k : ℕ} (hd : 1 ≤ D) (hk : (k:ℝ) < 2*D^2)
    (h : criterion (Fin 2 ⊕ Fin k) D L) : 2+(k:ℝ) < L := by
  by_contra! hl
  obtain ⟨s,hs⟩ := exists_nat_gt (max (1:ℝ) ((8*D+k)/(2*D^2-k)))
  have he : 1 < s := by exact_mod_cast (max_lt_iff.mp hs).1
  have hq := (div_lt_iff₀ (sub_pos.mpr hk)).mp (max_lt_iff.mp hs).2
  rw [mul_comm (s:ℝ)] at hq
  obtain ⟨u,hu,_,hb,hn⟩ := bad_scale hd he hq
  have hc : L ≤ (Fintype.card (Fin 2 ⊕ Fin k):ℝ) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
    exact hl
  apply hn
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  refine h (fun _ => s) (fun _ => hp) (equal_reference hc) _ ?_ ?_
  · intro i
    cases i with
    | inl i =>
      change (s:ℝ) ≤ ↑(u+1 : ℕ)
      exact_mod_cast hu
    | inr i => exact le_rfl
  intro i
  cases i with
  | inl i => exact hb
  | inr i => exact le_mul_of_one_le_left hp.le hd

theorem necessary (hd : 1 ≤ D)
    (test : ∀ k : ℕ, criterion (Fin 2 ⊕ Fin k) D L) :
    (↑⌈2*D^2⌉₊:ℝ)+1 < L := by
  let n : ℕ := ⌈2*D^2⌉₊
  have h₁ : (1:ℝ) ≤ n := (show (1:ℝ) ≤ 2*D^2 by nlinarith).trans (Nat.le_ceil _)
  have hn : 1 ≤ n := by exact_mod_cast h₁
  have he : (↑(n-1):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn,Nat.cast_one]
  have hh : (n:ℝ) < 2*D^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hk : (↑(n-1):ℝ) < 2*D^2 := by linarith
  have hs := row_lower hd hk (test _)
  change (n:ℝ)+1 < L
  linarith

theorem necessary_quadratic (hd : 1 ≤ D)
    (test : ∀ k : ℕ, criterion (Fin 2 ⊕ Fin k) D L) :
    2*D^2+1 < L :=
  lt_of_le_of_lt (add_le_add_left (Nat.le_ceil _) _) (necessary hd test)
end

end
end BiranII.UpperTail
