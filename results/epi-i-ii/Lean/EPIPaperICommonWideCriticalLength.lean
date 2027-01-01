import EPIPaperICommonWideHalfPeriod

/-! The switched short period from angular spacings, including incomplete final groups -/

namespace EPI.Moment.Rotation.Wide
noncomputable section
set_option autoImplicit false
open Finset
open ShortGrid
universe u
open Filter Topology
variable {s : Finset ℤ} {i j : ℤ} {m n : ℕ} {w f c : ℝ}

section
/-! Lower bounds for a specified number of consecutive gaps -/
def point (s : Finset ℤ) (m : ℕ) := if h : m < #s then s.orderEmbOfFin rfl ⟨m,h⟩ else 0

theorem point_mem (h : m < #s) : point s m ∈ s := by
  rw [point,dite_eq_left h]
  exact s.orderEmbOfFin_mem rfl _

theorem point_lt (h : m < n) (q : n < #s) : point s m < point s n := by
  rw [point,dite_eq_left (h.trans q),point,dite_eq_left q]
  exact (s.orderEmbOfFin rfl).strictMono h

def Spacing (s : Finset ℤ) (d : ℤ) : Prop := ∀ i ∈ s, ∀ j ∈ s, i < j → d ≤ j-i
def Miss (s : Finset ℤ) (q : ℤ) : Prop := ∀ i ∈ s, ∀ j ∈ s, j-i ≠ q

theorem Miss.step {q : ℤ} (h : Miss s q) (p : Spacing s q) : Spacing s (q+1) := by
  intro i a j b l
  have := h i a j b
  have := p i a j b l
  omega

theorem Spacing.run {d : ℤ} (p : Spacing s d) (t : m < #s) :
    (m:ℤ)*d ≤ point s m - point s 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    have a := p _ (point_mem (show n < #s by omega)) _ (point_mem t) (point_lt (by omega) t)
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [a,ih (by omega)]
end

section
/-! Two-gap and three-gap lower bounds without losing the last incomplete group -/
theorem Spacing.step (p : Spacing s 2) (t : n < #s) (h : m < n) :
    2 ≤ point s n - point s m :=
  p _ (point_mem (h.trans t)) _ (point_mem t) (point_lt h t)

theorem paired_span (p : Spacing s 2) (r : Miss s 3) (a : Miss s 4) (b : Miss s 5)
    (d : Miss s 6) (t : m < #s) :
    2*(m:ℤ)+5*(m/2:ℕ) ≤ point s m - point s 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases v : m < 2
    · have := p.run t
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    have w : k < #s := by omega
    have y := ih k (by omega) w
    have f := p.step (show k+1 < #s by omega) (show k < k+1 by omega)
    have g := p.step t (show k+1 < k+2 by omega)
    have z := point_mem w
    have l := point_mem t
    have := a _ z _ l
    have skip (i j : ℤ) (x : i ∈ s) (u : j ∈ s) (v : 2 ≤ j-i) :
        j-i=2 ∨ 7 ≤ j-i := by
      have := r i x j u
      have := a i x j u
      have := b i x j u
      have := d i x j u
      omega
    have := skip _ _ z (point_mem (show k+1 < #s by omega)) f
    have := skip _ _ (point_mem (show k+1 < #s by omega)) l g
    omega

theorem tripled_span (p : Spacing s 2) (r : Miss s 3) (a : Miss s 6) (b : Miss s 8)
    (t : m < #s) :
    2*(m:ℤ)+3*(m/3:ℕ) ≤ point s m - point s 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases v : m < 3
    · have := p.run t
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
    have w : k < #s := by omega
    have y := ih k (by omega) w
    have z : k+1 < #s := by omega
    have l : k+2 < #s := by omega
    have := p.step z (show k < k+1 by omega)
    have := p.step l (show k+1 < k+2 by omega)
    have := p.step t (show k+2 < k+3 by omega)
    have := r _ (point_mem w) _ (point_mem z)
    have := r _ (point_mem z) _ (point_mem l)
    have := r _ (point_mem l) _ (point_mem t)
    have := a _ (point_mem w) _ (point_mem t)
    have := b _ (point_mem w) _ (point_mem t)
    omega
end

section
/-! Exclude individual distances by a simultaneous open interval between consecutive integers -/
def Windowed (s : Finset ℤ) (c w f : ℝ) : Prop :=
  ∀ i ∈ s, arc c w i ≤ f

theorem Windowed.miss (p : Windowed s c w f) (q k : ℤ)
    (a : k+f < w*q) (b : w*q < k+1-f) : Miss s q := by
  intro i r j t e
  have h := p i r
  have g := p j t
  have u : 0 ≤ arc c w i := Int.fract_nonneg _
  have v : 0 ≤ arc c w j := Int.fract_nonneg _
  have l : arc c w j - arc c w i =
      w*q-((⌊c+w*j⌋-⌊c+w*i⌋:ℤ):ℝ) := by
    rw [← e]
    push_cast
    unfold arc Int.fract
    ring
  have x : (k:ℝ) < ↑(⌊c+w*j⌋-⌊c+w*i⌋) ∧ ↑(⌊c+w*j⌋-⌊c+w*i⌋:ℤ) < (k:ℝ)+1 :=
    ⟨by linarith,by linarith⟩
  have y : k < ⌊c+w*j⌋-⌊c+w*i⌋ ∧ ⌊c+w*j⌋-⌊c+w*i⌋ < k+1 := by exact_mod_cast x
  omega

theorem Windowed.two (p : Windowed s c w f) (h : f < w) (r : w < 1/2) : Spacing s 2 := by
  have e := p.miss 1 0 (by push_cast; linarith) (by push_cast; linarith)
  exact e.step (by intro i _ j _ g; omega)
end

section
/-! The integer number of gaps pays for the excess physical length -/
structure Budget (s : Finset ℤ) (m : ℕ) (A B σ : ℝ) : Prop where
  pos : 0 < σ
  lower : 1/2-B ≤ A
  cut : A ≤ σ*m
  terms : m < #s
  two : 2 ≤ m
  four : B ≤ 0.30 → 4 ≤ m

variable {A B σ : ℝ}

def Enough (s : Finset ℤ) (m : ℕ) (A B σ : ℝ) :=
  A+B ≤ σ * ((point s m:ℝ)-point s 0)

theorem Budget.rate (h : Budget s m A B σ) (d : ℝ)
    (x : 0 ≤ d) (e : A+B ≤ d*A)
    (p : d*m ≤ (point s m:ℝ)-point s 0) : Enough s m A B σ := by
  unfold Enough
  exact e.trans ((mul_le_mul_of_nonneg_left h.cut x).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left p h.pos.le)))

theorem Budget.plain (h : Budget s m A B σ) {d : ℤ} (x : 0 ≤ d)
    (e : A+B ≤ (d:ℝ)*A) (p : Spacing s d) : Enough s m A B σ := by
  apply h.rate _ (Int.cast_nonneg x) e
  rw [mul_comm]
  exact_mod_cast p.run h.terms
end

section
/-! Single-gap bounds whenever distance two is excluded -/
variable {A B σ : ℝ}

theorem Budget.no_double (h : Budget s m A B σ) (p : Windowed s c w f)
    (l : 0.37+σ ≤ w) (r : w < 17/36) (b : B ≤ 0.34001+σ)
    (g : B + 0.972*f ≤ 0.4068)
    (b₁ : B ≤ 0.4068) (v : Spacing s 2) (k : f < 1-2*w) : Enough s m A B σ := by
  have := h.lower
  have := h.pos
  have r2 := p.miss 2 0 (by push_cast; linarith) (by push_cast; linarith)
  have x : Spacing s 3 := r2.step v
  rcases le_or_gt B (1/3) with u|u
  · exact h.plain (by decide) (by push_cast; linarith) x
  have y : f < 0.076 := by linarith only [u,g]
  have r3 := p.miss 3 1 (by push_cast; linarith) (by push_cast; linarith)
  have r4 := p.miss 4 1 (by push_cast; linarith) (by push_cast; linarith)
  have z : Spacing s 5 := r4.step (r3.step x)
  rcases le_or_gt B 0.4 with a|a
  · exact h.plain (by decide) (by push_cast; linarith) z
  have r5 := p.miss 5 2 (by push_cast; linarith) (by push_cast; linarith)
  have t : Spacing s 6 := r5.step z
  exact h.plain (by decide) (by push_cast; linarith) t
end

section
/-! Grouped gaps rule out excess hits even when distance two is allowed -/
variable {A B σ : ℝ}

theorem Budget.with_double (h : Budget s m A B σ) (p : Windowed s c w f)
    (r : w < 17/36) (g : B + 0.972*f ≤ 0.4068) (x : 1/4 < B)
    (v : Spacing s 2) (k : 1-2*w ≤ f) : Enough s m A B σ := by
  have l := h.lower
  have y : f < 0.162 := by linarith only [x,g]
  have a : 0.419 < w := by linarith only [y,k]
  have r3 := p.miss 3 1 (by push_cast; linarith) (by push_cast; linarith)
  have r6 := p.miss 6 2 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt B 0.30 with t|t
  · have r8 := p.miss 8 3 (by push_cast; linarith) (by push_cast; linarith)
    have b := tripled_span v r3 r6 r8 h.terms
    have n := h.four t
    have q : 5*(m:ℤ) ≤ 2*(point s m - point s 0) := by omega
    have e : 5*(m:ℝ) ≤ 2*((point s m:ℝ) - point s 0) := by exact_mod_cast q
    exact h.rate (5/2) (by norm_num) (by linarith only [t,l]) (by linarith only [e])
  have z : f < 0.11 := by linarith only [t,g]
  have r4 := p.miss 4 1 (by push_cast; linarith) (by push_cast; linarith)
  have r5 := p.miss 5 2 (by push_cast; linarith) (by push_cast; linarith)
  have b := paired_span v r3 r4 r5 r6 h.terms
  have n := h.two
  have q : 7*(m:ℤ) ≤ 2*(point s m - point s 0) := by omega
  have e : 7*(m:ℝ) ≤ 2*((point s m:ℝ) - point s 0) := by exact_mod_cast q
  exact h.rate (7/2) (by norm_num) (by linarith only [k,r,g,l]) (by linarith only [e])
end

section
/-! The switched interval has at most the ceiling of the required width in lattice points -/
theorem switched_count {A B x y σ : ℝ}
    (p : Windowed s c w f) (v : Inside s x y)
    (e : σ*(y-x) ≤ A+B) (q : 1/2-B < A) (p₀ : 0 ≤ B) (a : 0 ≤ f)
    (u : 0 < σ) (z : σ ≤ 1/15) (l : 0.37+σ ≤ w) (r : w < 17/36)
    (h : B + 0.972*f ≤ 0.34001+σ) :
    (#s:ℤ) ≤ ⌈A/σ⌉ := by
  have g : B + 0.972*f ≤ 0.4068 := by linarith only [h,z]
  have b : B ≤ 0.4068 := by linarith only [g,a]
  have k : 1 < ⌈A/σ⌉ := by
    rw [Int.lt_ceil,Int.cast_one,lt_div_iff₀ u]
    linarith only [b,q,z]
  by_contra! t
  let m := ⌈A/σ⌉.toNat
  have j : (m:ℤ) = ⌈A/σ⌉ := Int.toNat_of_nonneg (by omega)
  have n : m < #s := by omega
  have d : Budget s m A B σ := by
    refine ⟨u,q.le,?_,n,by omega,?_⟩
    · rw [mul_comm,← div_le_iff₀ u,← Int.cast_natCast,j]
      exact Int.le_ceil _
    intro o
    have k' : 3 < ⌈A/σ⌉ := by
      rw [Int.lt_ceil,lt_div_iff₀ u]
      push_cast
      linarith only [z,o,q]
    omega
  have y₀ : f < w := by linarith only [h,l,z,p₀]
  have v₂ := p.two y₀ (by linarith only [r])
  have h₀ : Enough s m A B σ := by
    rcases le_or_gt B (1/4) with i|i
    · exact d.plain (by decide) (by push_cast; linarith only [q,i]) v₂
    rcases lt_or_ge f (1-2*w) with o|o
    · exact d.no_double p l r (by linarith only [h,a]) g b v₂ o
    exact d.with_double p r g i v₂ o
  have y₁ := (v _ (point_mem (show 0 < #s by omega))).1
  have y₂ := (v _ (point_mem n)).2
  exact (not_lt_of_ge (e.trans h₀)) (mul_lt_mul_of_pos_left (by linarith only [y₁,y₂]) u)
end

end
end EPI.Moment.Rotation.Wide
