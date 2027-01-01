import EPIPaperICommonFiniteMarkTwoHeights

/-! One small integral congruence and Cauchy–Schwarz suffice on both angular caps. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! The four paired deviations are controlled jointly, using the fixed ninth coordinate once. -/
open Matrix
variable {m : Fin 9 → ℤ} {μ : ℝ} {r s t u v k : ℤ}

def dev (m : Fin 9 → ℤ) (p q : Fin 9) := m p + m q - 2 * m 8

def spread (m : Fin 9 → ℤ) (μ : ℝ) := ∑ i, ((m i:ℝ)-μ)^2

def linear (m : Fin 9 → ℤ) (s t u v : ℤ) :=
  s*dev m 7 6 + t*dev m 2 1 + u*dev m 0 3 + v*dev m 5 4

def cost (s t u v : ℤ) := 2*(s^2+t^2+u^2+v^2) + 4*(s+t+u+v)^2

theorem paired_bound (m : Fin 9 → ℤ) (μ : ℝ) (s t u v : ℤ) :
    (linear m s t u v : ℝ)^2 ≤ (cost s t u v:ℝ) * spread m μ := by
  let b : Fin 9 → ℝ := ![u,t,t,u,v,v,s,s,-2*((s:ℝ)+t+u+v)]
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ b (fun i => (m i:ℝ)-μ)
  have x : ∑ i, b i * ((m i:ℝ)-μ) = (linear m s t u v:ℝ) := by
    norm_num [linear,dev,Fin.sum_univ_succ,b]
    ring
  have y : ∑ i, (b i)^2 = (cost s t u v:ℝ) := by
    norm_num [cost,Fin.sum_univ_succ,b]
    ring
  rw [x,y] at c
  exact c

theorem paired_limit (m : Fin 9 → ℤ) (μ : ℝ) (s t u v : ℤ) (h : spread m μ ≤ 7228000) :
    linear m s t u v ^ 2 ≤ cost s t u v * 7228000 := by
  have p : 0 ≤ cost s t u v := by unfold cost;positivity
  have a := (paired_bound m μ s t u v).trans (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ cost s t u v by exact_mod_cast p))
  exact_mod_cast a
end

section
/-! Small multiples modulo 13^19. The Cauchy estimate turns a congruence into an integral equality. -/
open Matrix
variable {m : Fin 9 → ℤ} {μ : ℝ} {r s t u v k : ℤ}

def residue (m : Fin 9 → ℤ) (k : ℤ) : Prop :=
  (13:ℤ)^19 ∣ 1067520295894017766957*k + linear m
    1057456346468905999818 1334515303020995388674 1083406153992332640568 1237814622688579645982

def Certificate (i r s t u v : ℤ) :=
  i*1067520295894017766957 ≡ r [ZMOD 13^19] ∧
  i*1057456346468905999818 ≡ s [ZMOD 13^19] ∧
  i*1334515303020995388674 ≡ t [ZMOD 13^19] ∧
  i*1083406153992332640568 ≡ u [ZMOD 13^19] ∧
  i*1237814622688579645982 ≡ v [ZMOD 13^19] ∧
  |r| * 410000 < 13^19 ∧ cost s t u v * 7228000 < (13^19 - |r| * 410000)^2

theorem small_linear {i : ℤ} (h : residue m k) (q : Certificate i r s t u v)
    (a : |k| ≤ 410000) (p : spread m μ ≤ 7228000) :
    r*k + linear m s t u v = 0 := by
  obtain ⟨l,b,c,d,e,w,z⟩ := q
  have t₁ := (l.mul_right k).add ((((b.mul_right (dev m 7 6)).add
    (c.mul_right (dev m 2 1))).add (d.mul_right (dev m 0 3))).add (e.mul_right (dev m 5 4)))
  have t₂ : (13:ℤ)^19 ∣ r*k + linear m s t u v := by
    unfold residue linear at h
    have t₃ := Int.ModEq.dvd t₁
    simp only [mul_assoc,← mul_add] at t₃
    exact (dvd_sub_left (dvd_mul_of_dvd_right h i)).mp t₃
  have g := (paired_limit m μ s t u v p).trans_lt z
  have j : |linear m s t u v| < 13^19 - |r| * 410000 := by
    by_contra! f
    have y := pow_le_pow_left₀ (sub_nonneg.mpr w.le) f 2
    rw [sq_abs] at y
    exact g.not_ge y
  have o := mul_le_mul_of_nonneg_left a (abs_nonneg r)
  rw [← abs_mul] at o
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs t₂
  have h : |r*k+linear m s t u v| < 13^19 := (abs_add_le _ _).trans_lt (by linarith only [o,j])
  rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos (by decide : (0:ℤ)<13^19)]
  exact h
end

section
/-! One congruence rules out inverse periods on both angular caps. The
separate absolute strip needs only one more multiple of the same congruence. -/
open Matrix
variable {m : Fin 9 → ℤ} {μ : ℝ} {r s t u v k : ℤ}

theorem row2 : Certificate 514696086488867803768 1835160555500454 (-6423400482679836) 104372007062617883 (-46690638096078372) (-23644147602504066) := by
  unfold Certificate
  decide +kernel

theorem row3 : Certificate 247302262134760234132 (-1217039052326279) (-104094817822595813) 118870529412813970 (-10694462721736877) (-64001336007382699) := by
  unfold Certificate
  decide +kernel

/-- Once an integral linear form vanishes, its coefficient ratio must
be at least the squared ratio of the exponent to the scatter. -/
theorem exclude_line {c : ℤ} (a : r ≠ 0)
    (d : cost s t u v ≤ r^2*c)
    (p : (c:ℝ)*spread m μ < (k:ℝ)^2)
    (h : r*k + linear m s t u v = 0) : False := by
  have f : (linear m s t u v:ℝ) = -((r:ℝ)*k) := by
    exact_mod_cast eq_neg_of_add_eq_zero_right h
  have b := paired_bound m μ s t u v
  rw [f,neg_sq,mul_pow] at b
  have w : 0 ≤ spread m μ := by unfold spread; positivity
  have y : (cost s t u v:ℝ) ≤ (r:ℝ)^2*c := by exact_mod_cast d
  have z : (r:ℝ) ≠ 0 := by exact_mod_cast a
  apply (mul_lt_mul_of_pos_left p (sq_pos_of_ne_zero z)).not_ge
  rw [← mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_right y w)

theorem single_row (a : |k| ≤ 410000) (p : spread m μ ≤ 7228000)
    (u : spread m μ ≤ 0.000001807*μ^2) (l : 0.13*μ ≤ k) (y : 0 < μ) :
    ¬ residue m k := by
  intro h
  refine exclude_line (μ:=μ) (c:=9026) (by decide) (by unfold cost; decide +kernel) ?_
    (small_linear h row2 a p)
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ 0.13*μ) l 2
  norm_num
  linarith only [w,u,sq_pos_of_pos y]

theorem small_scatter (a : |k| ≤ 410000) (p : spread m μ ≤ 7228000)
    (u : spread m μ ≤ 0.00000361*μ^2) (l : 0.13*μ ≤ k) (y : 0 < μ) :
    ¬ residue m k := by
  intro h
  have e : 4887360163327187*k + linear m 91248016857236141 89873484712421796
      (-82686813470419867) 16713040802374567 = 0 := by
    have h₂ := small_linear h row2 a p
    have h₃ := small_linear h row3 a p
    unfold linear at *
    linear_combination 2*h₂ - h₃
  refine exclude_line (μ:=μ) (c:=4190) (by decide) (by unfold cost; decide +kernel) ?_ e
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ 0.13*μ) l 2
  norm_num
  linarith only [w,u,sq_pos_of_pos y]
end

end
end EPI.Elliptic.FiniteMark
