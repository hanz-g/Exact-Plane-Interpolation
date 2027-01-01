import EPIPaperICommonEffectiveMark

/-! A rim certificate for the stronger proportional strips and the third integral total -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Use the mean directly when passing from angular caps to totals -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

def projection (m : Fin 10 → ℤ) := r*mean m
def gap (m : Fin 10 → ℤ) (d : ℝ) := d-total m/r

theorem projected (m : Fin 10 → ℤ) : (total m:ℝ)/r = projection m := by
  rw [div_eq_iff root_pos.ne',projection,mean]
  linear_combination -(total m/10)*square

theorem pythagoras (m : Fin 10 → ℤ) : mass m = norm m^2-projection m^2 := by
  rw [mass,projection,mul_pow,square]

theorem gap_iff (m : Fin 10 → ℤ) (d : ℝ) (j : Row) :
    gap m d ≤ j.rho^2/2*d ↔ d*j.cosine ≤ projection m := by
  rw [gap,projected,Row.cosine]
  constructor <;> intro h <;> linarith only [h]

theorem variance_nonnegative (m : Fin 10 → ℤ) : 0 ≤ mass m := by
  rw [← variance]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem norm_ge (m : Fin 10 → ℤ) : projection m ≤ norm m := by
  have h := variance_nonnegative m
  rw [pythagoras] at h
  have y : 0 ≤ norm m := Real.sqrt_nonneg _
  nlinarith only [h,y]

theorem mean_threshold {d : ℝ} (l : d*Row.large.cosine ≤ projection m)
    (k : 1581139 ≤ d) : 500000 ≤ mean m := norm_threshold k l

theorem signs (h : Cone j (mean m) (norm m)) (i : Fin 10) : 0 < m i := by
  have t : mass m < j.v*mean m^2 := h.spread
  have e := mul_le_mul_of_nonneg_right j.parameters.2.2.1 (sq_nonneg (mean m))
  have u := spread_one m i
  by_contra! b
  have c : (m i:ℝ) ≤ 0 := by exact_mod_cast b
  have y := mul_nonpos_of_nonpos_of_nonneg c h.posM.le
  unfold deviation at u
  linarith only [c,t,e,u,y,sq_nonneg (m i:ℝ),sq_pos_of_pos h.posM]
end Ten
end

section
/-! The unique direction in the deviation plane on the near rim -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

def Rim (j : Row) (v : Fin 10 → ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ ∑ i, (v i)^2 = 1 ∧ ∑ i, (v i-1/r)^2 = j.rho^2

def toward (j : Row) (m : Fin 10 → ℤ) (q : ℝ) (i : Fin 10) :=
  j.cosine/r+q*deviation m i

theorem translate (m : Fin 10 → ℤ) (q u : ℝ) :
    ∑ i, (u+q*deviation m i)^2 = 10*u^2+q^2*mass m := by
  calc
    _ = ∑ i, (u^2+(2*u*q)*deviation m i+q^2*deviation m i^2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,centered,mul_zero,add_zero,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,variance]
      push_cast
      rfl

theorem linear (m : Fin 10 → ℤ) (q : ℝ) :
    ∑ i, (m i:ℝ)*toward j m q i = j.cosine*projection m+q*mass m := by
  calc
    _ = ∑ i, (j.cosine/r*(m i:ℝ)+q*mean m*deviation m i+q*deviation m i^2) := by
      apply sum_congr rfl
      intro i _
      unfold toward deviation
      ring
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,centered,mul_zero,add_zero,variance]
      rw [show ∑ i, (m i:ℝ) = total m by simp [total],div_mul_eq_mul_div,
        mul_div_assoc,projected]

theorem unit (j : Row) (m : Fin 10 → ℤ) {q : ℝ} (t : q^2*mass m=1-j.cosine^2) :
    Rim j (toward j m q) := by
  have a (x : ℝ) : 10*(x/r)^2 = x^2 := by rw [div_pow,square]; ring
  have d : ∑ i, (toward j m q i-1/r)^2 = j.rho^2 := by
    have k (i : Fin 10) : toward j m q i-1/r = (j.cosine-1)/r+q*deviation m i := by
      unfold toward
      ring
    simp only [k,translate,t,a,Row.cosine]
    ring
  refine ⟨fun i => ?_,?_,d⟩
  · have u := single_le_sum (f:=fun i => (toward j m q i-1/r)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [d] at u
    have b : j.rho < 1/r := by
      rw [lt_div_iff₀ root_pos]
      cases j <;> norm_num [Row.rho] <;> linarith only [root_bounds.2]
    nlinarith only [b,j.parameters.1,u]
  simp only [toward,translate,a,t]
  ring
end Ten
end

section
/-! A single rim inequality recovers the exact angular hypothesis from the total -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

/-- A point outside the cap, under the total-order hypothesis, has a strict separating
direction on the rim. No angular functions and no nefness at interior points are needed. -/
theorem separates {d : ℝ} (a : 0 < d) (u : d*j.cosine ≤ projection m)
    (b : projection m < norm m*j.cosine) :
    ∃ v, Rim j v ∧ d < ∑ i, (m i:ℝ)*v i := by
  let s := 1-j.cosine^2
  have sp : 0 < s := by cases j <;> norm_num [s,Row.cosine,Row.rho]
  have p := j.cosine_pos
  have x : 0 < projection m := lt_of_lt_of_le (mul_pos a p) u
  have g : d < norm m := (mul_lt_mul_iff_left₀ p).mp (u.trans_lt b)
  have l : s*d^2 < mass m := by
    have y := pow_lt_pow_left₀ b x.le (by decide : (2:ℕ)≠0)
    have z := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ g a.le (by decide : (2:ℕ)≠0)) sp
    rw [pythagoras]
    unfold s at z ⊢
    linarith only [y,z]
  have e := lt_trans (mul_pos sp (sq_pos_of_pos a)) l
  let q := Real.sqrt (s/mass m)
  have t : q^2*mass m = s := by
    rw [Real.sq_sqrt (div_pos sp e).le,div_mul_cancel₀ _ e.ne']
  have jmp : s*d < q*mass m := by
    have w : (s*d)^2 < (q*mass m)^2 := by
      rw [mul_pow,mul_pow,show q^2*mass m^2 = s*mass m by
        rw [sq (mass m),← mul_assoc,t]]
      linarith only [mul_lt_mul_of_pos_left l sp]
    exact (sq_lt_sq₀ (mul_pos sp a).le
      (mul_nonneg (Real.sqrt_nonneg _) e.le)).mp w
  refine ⟨toward j m q,unit j m t,?_⟩
  rw [linear]
  unfold s at jmp
  linarith only [jmp,mul_le_mul_of_nonneg_left u p.le]

def Passes (j : Row) (m : Fin 10 → ℤ) (d : ℝ) :=
  ∀ v, Rim j v → ∑ i, (m i:ℝ)*v i ≤ d

theorem recover {d : ℝ} (a : 0 < d) (u : d*j.cosine ≤ projection m)
    (k : j=.large → 1581139 ≤ d) (h : Passes j m d) :
    (∀ i, 0 < m i) ∧ theta m ≤ j.rho ∧ (j=.large → 500000 ≤ mean m) := by
  have z : norm m*j.cosine ≤ projection m := le_of_not_gt fun g => by
    obtain ⟨v,b,w⟩ := separates a u g
    exact w.not_ge (h v b)
  have t : j=.large → 500000 ≤ mean m := by
    intro b
    subst j
    exact mean_threshold u (k rfl)
  have x : 0 < projection m := lt_of_lt_of_le (mul_pos a j.cosine_pos) u
  have y : 0 < mean m := pos_of_mul_pos_right x root_pos.le
  have v : Cone j (mean m) (norm m) := ⟨y,x.trans_le (norm_ge m),z,t⟩
  exact ⟨signs v,(angular (signs v)).mpr z,t⟩
end Ten
end

section
/-! Closed gap constants and the additional total at degree 7182714 -/
namespace Ten
variable {j : Row} {m : Fin 10 → ℤ}

/-- Transfer from an angular cap to a bound on the gap. The only geometric premises are the
index lower bound, the rim tests when effective, and exactness on the cap. -/
theorem transfer {d : ℝ} {h χ : ℤ} (a : 0 < d) (k : j=.large → 1581139 ≤ d)
    (b : gap m d ≤ j.rho^2/2*d) (h0 : max χ 0 ≤ h)
    (w : 0 < h → Passes j m d)
    (c : (∀ i, 0 < m i) → theta m ≤ j.rho → (j=.large → 500000 ≤ mean m) →
      h = max χ 0) : h = max χ 0 := by
  by_cases y : 0 < h
  · obtain ⟨p,q,t⟩ := recover a ((gap_iff m d j).mp b) k (w y)
    exact c p q t
  omega

theorem gap_all {d : ℝ} (a : 0 < d) (b : gap m d ≤ 0.0000000000045*d)
    (w : Passes .all m d) :
    (∀ i, 0 < m i) ∧ theta m ≤ 0.000003 := by
  have t : gap m d ≤ Row.all.rho^2/2*d := by norm_num [Row.rho] at b ⊢; exact b
  obtain ⟨p,q,_⟩ := recover a ((gap_iff m d .all).mp t) (by simp) w
  exact ⟨p,q⟩

theorem gap_large {d : ℝ} (k : 1581139 ≤ d) (b : gap m d ≤ 0.0000000903125*d)
    (w : Passes .large m d) :
    (∀ i, 0 < m i) ∧ theta m ≤ 0.000425 ∧ 500000 ≤ mean m := by
  have t : gap m d ≤ Row.large.rho^2/2*d := by norm_num [Row.rho] at b ⊢; exact b
  obtain ⟨p,q,e⟩ := recover (by linarith only [k] : 0 < d)
    ((gap_iff m d .large).mp t) (fun _ => k) w
  exact ⟨p,q,e rfl⟩

theorem least_total (m : Fin 10 → ℤ) :
    gap m 7182714 ≤ 0.0000000903125*7182714 ↔ 22713734 ≤ total m := by
  rw [gap,sub_le_comm,le_div_iff₀ root_pos]
  constructor
  · intro h
    have t : (22713733:ℝ) < total m := by linarith only [h,root_bounds.1]
    have u : 22713733 < total m := by exact_mod_cast t
    omega
  intro h
  have u : (22713734:ℝ) ≤ total m := by exact_mod_cast h
  linarith only [u,root_bounds.2]

theorem third (k : 22713734 ≤ total m) (w : Passes .large m 7182714) :
    (∀ i, 0 < m i) ∧ theta m ≤ 0.000425 ∧ 500000 ≤ mean m :=
  gap_large (by norm_num) ((least_total m).mpr k) w
end Ten
end

end
end EPI.Mixed.Effective
