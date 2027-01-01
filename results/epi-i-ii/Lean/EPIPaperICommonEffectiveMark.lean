import EPIPaperICommonEffectiveRadial
import EPIPaperICommonEffectiveCrossing

/-! The integral variance gap and choice of a marked order throughout the strip -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Euclidean normalization and centered squares for ten integral marks -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

def total (m : Fin 10 → ℤ) := ∑ i, m i
def mean (m : Fin 10 → ℤ) := (total m:ℝ)/10
def norm (m : Fin 10 → ℤ) := Real.sqrt (∑ i, (m i:ℝ)^2)
def deviation (m : Fin 10 → ℤ) (i : Fin 10) := (m i:ℝ)-mean m
def mass (m : Fin 10 → ℤ) := (norm m)^2-10*(mean m)^2
def theta (m : Fin 10 → ℤ) :=
  Real.sqrt (∑ i, ((m i:ℝ)/norm m - 1/r)^2)

theorem summed (m : Fin 10 → ℤ) : (∑ i, (m i:ℝ)) = 10*mean m := by
  unfold mean total
  push_cast
  ring

theorem norm_sq (m : Fin 10 → ℤ) : (norm m)^2 = ∑ i, (m i:ℝ)^2 := by
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem mean_pos (p : ∀ i, 0 < m i) : 0 < mean m := by
  have h : 0 < total m := sum_pos (fun i _ => p i) univ_nonempty
  unfold mean
  positivity

theorem norm_pos (p : ∀ i, 0 < m i) : 0 < norm m := by
  unfold norm
  exact Real.sqrt_pos.mpr (sum_pos
    (fun i _ => sq_pos_of_pos (by exact_mod_cast p i : 0 < (m i:ℝ))) univ_nonempty)

theorem centered (m : Fin 10 → ℤ) : ∑ i, deviation m i = 0 := by
  simp only [deviation,sum_sub_distrib,summed,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem shift (m : Fin 10 → ℤ) (c : ℝ) :
    ∑ i, (deviation m i+c)^2 = mass m+10*c^2 := by
  calc
    _ = ∑ i, ((m i:ℝ)^2 + 2*(c-mean m)*(m i) + (c-mean m)^2) := by
      apply sum_congr rfl
      intro i _
      unfold deviation
      ring
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,← norm_sq,summed,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mass]
      push_cast
      ring

theorem variance (m : Fin 10 → ℤ) : ∑ i, (deviation m i)^2 = mass m := by
  simpa using shift m 0

theorem spread_one (m : Fin 10 → ℤ) (i : Fin 10) :
    10/9*(deviation m i)^2 ≤ mass m := by
  have t := single_le_sum (f := fun l => (deviation m l+deviation m i/9)^2)
    (fun l _ => sq_nonneg _) (mem_univ i)
  rw [shift] at t
  linarith only [t]
end Ten
end

section
/-! The discrete variance gap needs only one integer rounding inequality -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

theorem square_bound (z : ℤ) : (z:ℝ) ≤ (z:ℝ)^2 := by
  rcases le_or_gt z 0 with h|h
  · exact (show (z:ℝ) ≤ 0 by exact_mod_cast h).trans (sq_nonneg _)
  have p : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  nlinarith only [p]

theorem rounding (m : Fin 10 → ℤ) (l : ℤ) :
    10*(mean m-l) ≤ mass m+10*(mean m-l)^2 := by
  rw [← shift]
  have h (i : Fin 10) : (m i:ℝ)-l ≤ (deviation m i+(mean m-l))^2 := by
    have t := square_bound (m i-l)
    push_cast at t
    unfold deviation
    rwa [sub_add_sub_cancel]
  have t := sum_le_sum (s:=univ) fun i _ => h i
  simp only [sum_sub_distrib,summed,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  push_cast at t
  linarith only [t]

theorem integral_mean (p : ∃ i k, m i ≠ m k) {l : ℤ} (h : mean m=l) : 1 ≤ mass m := by
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ l := by
    by_contra! w
    obtain ⟨i,k,n⟩ := p
    exact n ((w i).trans (w k).symm)
  have t : (1:ℝ) ≤ (deviation m i)^2 := by
    rw [deviation,h]
    rcases lt_or_gt_of_ne hi with v|v
    · have y : (m i:ℝ)+1 ≤ l := by exact_mod_cast (show m i+1 ≤ l by omega)
      nlinarith only [y]
    have y : (l:ℝ)+1 ≤ m i := by exact_mod_cast (show l+1 ≤ m i by omega)
    nlinarith only [y]
  linarith only [t,spread_one m i]

theorem discrete (p : ∃ i k, m i ≠ m k) : 0.9 ≤ mass m := by
  let l := total m / 10
  by_cases k : total m=10*l
  · have v : mean m=l := by
      rw [mean,k]
      push_cast
      ring
    linarith only [integral_mean p v]
  have a : (10:ℝ)*l+1 ≤ total m := by
    exact_mod_cast (show 10*l+1 ≤ total m by unfold l at *; omega)
  have b : (total m:ℝ) ≤ 10*l+9 := by
    exact_mod_cast (show total m ≤ 10*l+9 by unfold l; omega)
  have u : 0.1 ≤ mean m-l := by unfold mean; linarith only [a]
  have v : mean m-l ≤ 0.9 := by unfold mean; linarith only [b]
  linarith only [rounding m l,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
end Ten
end

section
/-! Exactly the Euclidean distance to the normalized equal ray -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

theorem distance (h : 0 < norm m) :
    (norm m)^2*(theta m)^2 = 2*norm m*(norm m-r*mean m) := by
  rw [theta,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum]
  have t : norm m/r = norm m*r/10 := by
    have z := root_pos
    rw [div_eq_iff z.ne']
    linear_combination -(norm m/10) * square
  calc
    _ = ∑ i, (deviation m i + (mean m - norm m/r))^2 := by
      apply sum_congr rfl
      intro i _
      rw [← mul_pow,mul_sub,mul_div_cancel₀ _ h.ne']
      unfold deviation
      ring
    _ = _ := by
      rw [shift,mass,t]
      linear_combination (norm m^2/10) * square

theorem angular (p : ∀ i, 0 < m i) :
    theta m ≤ j.rho ↔ norm m*j.cosine ≤ r*mean m := by
  have h := norm_pos p
  have y : 0 ≤ theta m := Real.sqrt_nonneg _
  have z := j.parameters.1
  rw [← sq_le_sq₀ y z.le,← mul_le_mul_iff_right₀ (sq_pos_of_pos h),distance h,Row.cosine]
  constructor
  · intro t
    apply (mul_le_mul_iff_right₀ h).mp
    linarith only [t]
  intro t
  linarith only [mul_le_mul_of_nonneg_left t h.le]

theorem cone (p : ∀ i, 0 < m i) (b : theta m ≤ j.rho)
    (c : j=.large → 500000 ≤ mean m) : Cone j (mean m) (norm m) :=
  ⟨mean_pos p,norm_pos p,(angular p).mp b,c⟩

theorem large (p : ∀ i, 0 < m i) (b : theta m ≤ 0.000425)
    (c : 1581139 ≤ norm m) : Cone .large (mean m) (norm m) :=
  cone p b fun _ => norm_threshold c ((angular (j:=.large) p).mp b)
end Ten
end

section
/-! Count the terms of a common translated square to get the two sharp quantiles -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

/-- Discard all unselected squares after a common translation. -/
theorem count (m : Fin 10 → ℤ) (s : Finset (Fin 10)) (c a : ℝ)
    (h : ∀ i ∈ s, a^2 ≤ (deviation m i+c)^2) {k : ℕ} (v : k ≤ s.card) :
    (k:ℝ)*a^2 ≤ mass m+10*c^2 := by
  calc
    _ ≤ (s.card:ℝ)*a^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast v) (sq_nonneg _)
    _ = ∑ _i ∈ s, a^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (deviation m i+c)^2 := sum_le_sum h
    _ ≤ ∑ i, (deviation m i+c)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _
    _ = _ := shift m c

theorem negative (s : Finset (Fin 10)) {a : ℝ} (p : 0 < a)
    (l : ∀ i ∈ s, deviation m i ≤ -a) (k : 5 ≤ s.card) : 10*a^2 ≤ mass m := by
  have y := count m s (-a) (2*a) (fun i hi => by
    have u := l i hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ 3*a-deviation m i by linarith only [p,u])]) k
  push_cast at y
  linarith only [y]

theorem positive (s : Finset (Fin 10)) {b : ℝ} (p : 0 < b)
    (l : ∀ i ∈ s, b ≤ deviation m i) (k : 6 ≤ s.card) : 15*b^2 ≤ mass m := by
  have y := count m s (3*b/2) (5*b/2) (fun i hi => by
    have u := l i hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ deviation m i+4*b by linarith only [p,u])]) k
  push_cast at y
  linarith only [y]

def Admissible (j : Row) (m : Fin 10 → ℤ) (i : Fin 10) :=
  -j.α*mean m ≤ deviation m i ∧ deviation m i ≤ j.β*mean m

theorem admissible (h : Cone j (mean m) (norm m)) : ∃ i, Admissible j m i := by
  let s := univ.filter fun i => deviation m i < -j.α*mean m
  have w : mass m < j.v*mean m^2 := h.spread
  have q := sq_pos_of_pos h.posM
  obtain ⟨a,b,x,y,_⟩ := j.cap_margin
  by_contra bad
  by_cases k : 5 ≤ s.card
  · have t := negative s (mul_pos a h.posM) (m:=m) (by
      intro i hi
      rw [← neg_mul]
      exact (mem_filter.mp hi).2.le) k
    linarith only [t,w,mul_lt_mul_of_pos_right x q]
  have e : 6 ≤ sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  have t := positive sᶜ (mul_pos b h.posM) (m:=m) (by
    intro i hi
    have l : -j.α*mean m ≤ deviation m i :=
      le_of_not_gt fun c => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,c⟩)
    exact le_of_not_gt fun c => bad ⟨i,l,c.le⟩) e
  linarith only [t,w,mul_lt_mul_of_pos_right y q]
end Ten
end

section
/-! An admissible mark always leaves two distinct short orders after at most one swap -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

theorem others (i : Fin 10) : ∃ a b : Fin 10, a ≠ i ∧ b ≠ i ∧ a ≠ b := by
  by_cases h : i=0
  · exact ⟨1,2,by omega,by omega,by decide⟩
  by_cases k : i=1
  · exact ⟨0,2,Ne.symm h,by omega,by decide⟩
  exact ⟨0,1,Ne.symm h,Ne.symm k,by decide⟩

theorem swap {i a : Fin 10} (p : 0 < mean m)
    (b : Admissible j m i) (s : ∀ k, k ≠ i → m k = m a) :
    Admissible j m a := by
  have t : ∑ k, (deviation m k-deviation m a) = deviation m i-deviation m a := by
    apply sum_eq_single_of_mem i (mem_univ i)
    intro k _ n
    simp only [deviation,s k n,sub_self]
  simp only [sum_sub_distrib,centered,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at t
  push_cast at t
  obtain ⟨_,_,_,_,x,y⟩ := j.cap_margin
  constructor
  · linarith only [b.2,t,mul_le_mul_of_nonneg_right y p.le]
  linarith only [b.1,t,mul_le_mul_of_nonneg_right x p.le]

theorem mark (h : Cone j (mean m) (norm m)) (p : ∃ i k, m i ≠ m k) :
    ∃ i a b, Admissible j m i ∧ a ≠ i ∧ b ≠ i ∧ m a ≠ m b := by
  obtain ⟨i,t⟩ := admissible h
  obtain ⟨a,b,x,y,z⟩ := others i
  by_cases w : ∀ k, k ≠ i → m k = m a
  · refine ⟨a,i,b,swap h.posM t w,x.symm,z.symm,?_⟩
    intro e
    have u (k : Fin 10) : m k = m a := by
      by_cases k0 : k=i
      · exact k0 ▸ e.trans (w b y)
      exact w k k0
    obtain ⟨l,n,g⟩ := p
    exact g ((u l).trans (u n).symm)
  push Not at w
  obtain ⟨k,l,n⟩ := w
  exact ⟨i,k,a,t,l,x,n⟩
end Ten
end

section
/-! Move the distinguished entry to zero without losing the unequal short orders -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

theorem perm (m : Fin 10 → ℤ) (σ : Equiv.Perm (Fin 10)) :
    mean (m ∘ σ) = mean m ∧ norm (m ∘ σ) = norm m := by
  unfold mean norm total
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ m,Equiv.sum_comp σ (fun i => (m i:ℝ)^2)]
  exact ⟨rfl,rfl⟩

def Marked (j : Row) (m : Fin 10 → ℤ) :=
  Admissible j m 0 ∧ ∃ a b : Fin 10, a ≠ 0 ∧ b ≠ 0 ∧ m a ≠ m b

theorem reorder (h : Cone j (mean m) (norm m)) (p : ∃ i k, m i ≠ m k) :
    ∃ σ : Equiv.Perm (Fin 10), Cone j (mean (m ∘ σ)) (norm (m ∘ σ)) ∧ Marked j (m ∘ σ) := by
  obtain ⟨i,a,b,t,x,y,z⟩ := mark h p
  let σ := Equiv.swap 0 i
  have k : σ 0 = i := Equiv.swap_apply_left _ _
  have q (a : Fin 10) (w : a ≠ i) : σ.symm a ≠ 0 :=
    fun e => w (by rw [← k,← e,σ.apply_symm_apply])
  obtain ⟨l,u⟩ := perm m σ
  refine ⟨σ,by rw [l,u]; exact h,?_,σ.symm a,σ.symm b,q a x,q b y,?_⟩
  · simp only [Admissible,deviation,l,Function.comp_apply,k]
    exact t
  simpa only [Function.comp_apply,σ.apply_symm_apply] using z
end Ten
end

section
/-! Every nonconstant angular input admits the full Euler band -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

def strip (m : Fin 10 → ℤ) (d : ℝ) : Strip := ⟨mean m,d,deviation m 0⟩

theorem band (h : Cone j (mean m) (norm m)) (p : Marked j m) {d : ℝ}
    (l : norm m ≤ d) (w : d ≤ norm m+r-3) : Band j (strip m d) := by
  obtain ⟨t,a,b,_,_,q⟩ := p
  have v := discrete ⟨a,b,q⟩
  have u := spread_one m 0
  unfold mass at u v
  have y := h.euler v l w
  refine ⟨h.scale v,h.degree (by linarith only [v]) l w,t,?_⟩
  simp only [Strip.A,strip]
  constructor
  · linarith only [(abs_le.mp y).1,u]
  linarith only [(abs_le.mp y).2,h.spread,sq_nonneg (deviation m 0)]

theorem layout (p : ∀ i, 0 < m i) (b : theta m ≤ j.rho)
    (c : j=.large → 500000 ≤ mean m) (n : ∃ i k, m i ≠ m k) :
    ∃ σ : Equiv.Perm (Fin 10), Marked j (m ∘ σ) ∧
      ∀ d : ℝ, norm m ≤ d → d ≤ norm m+r-3 → Band j (strip (m ∘ σ) d) := by
  obtain ⟨σ,h,y⟩ := reorder (cone p b c) n
  refine ⟨σ,y,fun d u v => band h y ?_ ?_⟩ <;> rwa [(perm m σ).2]
end Ten
end

end
end EPI.Mixed.Effective
