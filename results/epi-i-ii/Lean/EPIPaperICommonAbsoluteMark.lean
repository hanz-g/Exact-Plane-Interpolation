import EPIPaperICommonEffectiveTotals

/-! From the effective rim to the choice of mark in the fixed strip -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! A rim test at the direction of the centered component gives an exact square inequality -/
namespace Ten
variable {m : Fin 10 → ℤ} {j : Row} {d M W : ℝ}

theorem rim_square (p : Passes j m d) :
    (1-j.cosine^2)*mass m ≤ (d-j.cosine*projection m)^2 := by
  rcases (variance_nonnegative m).eq_or_lt with k|k
  · rw [← k,mul_zero]
    exact sq_nonneg _
  have y : 0 < 1-j.cosine^2 := by cases j <;> norm_num [Row.cosine,Row.rho]
  let z := Real.sqrt ((1-j.cosine^2)/mass m)
  have a : z^2*mass m=1-j.cosine^2 := by
    rw [Real.sq_sqrt (div_pos y k).le,div_mul_cancel₀ _ k.ne']
  have h := p _ (unit j m a)
  rw [linear] at h
  have e : z*mass m ≤ d-j.cosine*projection m := by linarith only [h]
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) k.le) e 2)
  rw [mul_pow,sq (mass m),← mul_assoc,a]

theorem inside_mass (h : 158000 ≤ M) (g : d-r*M ≤ 0.0816)
    (t : 0 ≤ d) (l : W ≤ d^2-(r*M)^2) : W < 0.564*M := by
  have u := pow_le_pow_left₀ t (show d ≤ r*M+0.0816 by linarith only [g]) 2
  have v := mul_le_mul_of_nonneg_right root_bounds.2.le (show 0≤M by linarith only [h])
  linarith only [u,h,v,l]

theorem outside_mass (h : 158000 ≤ M) (g : d-r*M ≤ 0.0816) (s : 0 ≤ d-r*M)
    (t : r*M < d*Row.large.cosine)
    (e : (1-Row.large.cosine^2)*W ≤ (d-Row.large.cosine*(r*M))^2) :
    W < 0.564*M := by
  have p : 0 ≤ M := by linarith only [h]
  have a := mul_le_mul_of_nonneg_right root_bounds.1.le p
  have b := mul_le_mul_of_nonneg_right root_bounds.2.le p
  norm_num [Row.cosine,Row.rho] at e t
  have y : M ≤ 286000 := by linarith only [a,g,t]
  have l : 0 ≤ d-(1-0.000425^2/2)*(r*M) := by linarith only [s,a,h]
  have u : d-(1-0.000425^2/2)*(r*M) ≤ 0.0816+0.000000286*M := by linarith only [g,b,p]
  have z := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr y)
  linarith only [pow_le_pow_left₀ l u 2,e,z,h,y]

end Ten
end

section
/-! A variance estimate at effective orders for all degrees at least 500000 -/
namespace Ten
variable {m : Fin 10 → ℤ} {j : Row} {d M W : ℝ}

structure Fixed (m : Fin 10 → ℤ) (d : ℝ) : Prop where
  scale : 158000 ≤ mean m
  above : r*mean m ≤ d
  below : d-r*mean m ≤ 0.0816
  spread : mass m < 0.564*mean m

theorem fixed_strip (l : 500000 ≤ d) (z : 0 ≤ gap m d) (b : gap m d ≤ 0.0816)
    (p : Passes .large m d) (u : norm m*Row.large.cosine ≤ projection m → norm m ≤ d) :
    Fixed m d := by
  rw [gap,projected,projection] at b z
  have a : 158000 ≤ mean m := by
    apply (mul_le_mul_iff_right₀ root_pos).mp
    linarith only [b,l,root_bounds.2]
  refine ⟨a,by linarith only [z],b,?_⟩
  rcases le_or_gt (d*Row.large.cosine) (projection m) with e|e
  · have t : norm m*Row.large.cosine ≤ projection m := by
      by_contra! h
      obtain ⟨v,k,w⟩ := separates (by linarith only [l]) e h
      exact w.not_ge (p v k)
    apply inside_mass a b (by linarith only [l])
    rw [pythagoras,projection]
    linarith only [pow_le_pow_left₀ (show 0 ≤ norm m from Real.sqrt_nonneg _) (u t) 2]
  exact outside_mass a b z e (rim_square p)

theorem Fixed.signs (h : Fixed m d) (i : Fin 10) : 0 < m i := by
  by_contra! u
  have p : (m i:ℝ) ≤ 0 := by exact_mod_cast u
  have t := spread_one m i
  unfold deviation at t
  have a : 1 ≤ mean m := by linarith only [h.scale]
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ mean m by linarith only [a])
  have v := pow_le_pow_left₀ (by linarith only [a] : 0 ≤ mean m)
    (show mean m ≤ mean m - (m i:ℝ) by linarith only [p]) 2
  linarith only [a,b,v,h.spread,t]

end Ten
end

section
/-! On ten centered coordinates one mark has a sharp two-sided variance penalty -/
namespace Ten
variable {m : Fin 10 → ℤ} {j : Row} {d M W : ℝ}

def penalty (t : ℝ) : ℝ := max (-t/1.871) t

theorem penalty_bounds (t : ℝ) :
    0 ≤ penalty t ∧ -1.871*penalty t ≤ t ∧ t ≤ penalty t := by
  have a := le_max_left (-t/1.871) t
  have b := le_max_right (-t/1.871) t
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.871)] at a
  unfold penalty
  exact ⟨by linarith only [a,b],by linarith only [a],b⟩

theorem four_seven {b : ℝ} (a : 0 ≤ b) (c : ∀ i, b ≤ penalty (deviation m i)) :
    70/3*b^2 ≤ mass m := by
  let s := univ.filter fun i => deviation m i ≤ -1.871*b
  by_cases z : 4 ≤ s.card
  · let u := 1.871*b
    have p : 0 ≤ u := by unfold u;positivity
    have t := count m s (-2*u/3) (5*u/3) (fun i hi => by
      have v : deviation m i ≤ -u := by unfold u; linarith only [(mem_filter.mp hi).2]
      have r := pow_le_pow_left₀ (by linarith only [p] : 0 ≤ 5*u/3)
        (show 5*u/3 ≤ -(deviation m i+ -2*u/3) by linarith only [v]) 2
      rwa [neg_sq] at r) z
    unfold u at t
    push_cast at t
    linarith only [t,sq_nonneg b]
  have u : 7 ≤ sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  have t := count m sᶜ (7*b/3) (10*b/3) (fun i hi => by
    have p : -1.871*b < deviation m i :=
      lt_of_not_ge fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have v := (le_max_iff.mp (c i)).resolve_left (by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<1.871)]; linarith only [p])
    exact pow_le_pow_left₀ (by linarith only [a]) (by linarith only [v]) 2) u
  push_cast at t
  linarith only [t]

end Ten
end

section
/-! Choose the absolute-strip mark while retaining two unequal short positions -/
namespace Ten
variable {m : Fin 10 → ℤ} {j : Row} {d M W : ℝ}

def Best (m : Fin 10 → ℤ) (i : Fin 10) :=
  ∀ a, penalty (deviation m i) ≤ penalty (deviation m a)

theorem Best.short {i a : Fin 10} (b : Best m i)
    (s : ∀ k, k ≠ i → m k = m a) : Best m a := by
  have t : ∑ k, (deviation m k-deviation m a) = deviation m i-deviation m a := by
    apply sum_eq_single_of_mem i (mem_univ i)
    intro k _ n
    simp only [deviation,s k n,sub_self]
  simp only [sum_sub_distrib,centered,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  push_cast at t
  obtain ⟨p,x,y⟩ := penalty_bounds (deviation m i)
  have u : penalty (deviation m a) ≤ penalty (deviation m i) := by
    apply max_le
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.871)]
      linarith only [p,x,y,t]
    linarith only [p,x,y,t]
  exact fun k => u.trans (b k)

theorem best_mark (p : ∃ i k, m i ≠ m k) :
    ∃ i a b, Best m i ∧ a ≠ i ∧ b ≠ i ∧ m a ≠ m b := by
  obtain ⟨i,_,u⟩ := exists_min_image univ (fun i => penalty (deviation m i)) univ_nonempty
  have t : Best m i := fun k => u k (mem_univ k)
  obtain ⟨a,b,x,y,z⟩ := others i
  by_cases w : ∀ k, k ≠ i → m k = m a
  · refine ⟨a,i,b,t.short w,x.symm,z.symm,?_⟩
    intro e
    have r (k : Fin 10) : m k = m a := by
      by_cases h : k=i
      · exact h ▸ e.trans (w b y)
      exact w k h
    obtain ⟨l,n,g⟩ := p
    exact g ((r l).trans (r n).symm)
  push Not at w
  obtain ⟨k,l,n⟩ := w
  exact ⟨i,k,a,t,l,x,n⟩

theorem arrange_mark (p : ∃ i k, m i ≠ m k) :
    ∃ σ : Equiv.Perm (Fin 10), Best (m ∘ σ) 0 ∧
      ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ (m ∘ σ) a ≠ (m ∘ σ) b := by
  obtain ⟨i,a,b,t,x,y,z⟩ := best_mark p
  let σ := Equiv.swap 0 i
  have k : σ 0 = i := Equiv.swap_apply_left _ _
  have q (a : Fin 10) (w : a ≠ i) : σ.symm a ≠ 0 :=
    fun e => w (by rw [← k,← e,σ.apply_symm_apply])
  refine ⟨σ,?_,σ.symm a,σ.symm b,q a x,q b y,?_⟩
  · intro l
    simpa only [deviation,(perm m σ).1,Function.comp_apply,k] using t (σ l)
  simpa only [Function.comp_apply,σ.apply_symm_apply] using z

end Ten
end

section
/-! The affine lower allowance for the mark and the variance forcing in the outer ranges -/
namespace Ten
variable {m : Fin 10 → ℤ} {j : Row} {d M W : ℝ}

theorem Best.penalty_sq {i : Fin 10} (b : Best m i) :
    70/3*(penalty (deviation m i))^2 ≤ mass m :=
  four_seven (penalty_bounds _).1 b

theorem Best.estimates {i : Fin 10} (b : Best m i) (h : Fixed m d) :
    (deviation m i)^2 < 0.0847*mean m ∧
    -0.000370*mean m-58 < deviation m i ∧ deviation m i < 0.000392*mean m := by
  let t := deviation m i
  let v := penalty t
  obtain ⟨a,u,r⟩ := penalty_bounds t
  have p : 70/3*v^2 < 0.564*mean m := b.penalty_sq.trans_lt h.spread
  have x : t^2 ≤ (1.871*v)^2 := by
    rw [← sq_abs t]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [u],by linarith only [a,r]⟩
  have y : t^2 < 0.0847*mean m := by linarith only [p,x,h.scale]
  refine ⟨y,?_,?_⟩
  · by_contra! z
    change t ≤ _ at z
    have s := pow_le_pow_left₀ (by linarith only [h.scale] : 0 ≤ 0.000370*mean m+58)
      (show 0.000370*mean m+58 ≤ -t by linarith only [z]) 2
    linarith only [s,y,sq_nonneg (0.000370*mean m-58),h.scale]
  · by_contra! z
    change _ ≤ t at z
    have s := pow_le_pow_left₀ (by linarith only [h.scale]) (z.trans r) 2
    have q := mul_le_mul_of_nonneg_right h.scale (show 0 ≤ mean m by linarith only [h.scale])
    linarith only [q,s,p,h.scale]

theorem Best.outer {i : Fin 10} (b : Best m i) (h : Fixed m d)
    (e : deviation m i ≤ -0.000350*mean m ∨ 0.000095*mean m ≤ deviation m i) :
    0.033*mean m < mass m := by
  obtain ⟨_,u,r⟩ := penalty_bounds (deviation m i)
  have a : 0.000095*mean m ≤ penalty (deviation m i) := by
    rcases e with l|l <;> linarith only [l,u,r,h.scale]
  have v := pow_le_pow_left₀ (by linarith only [h.scale]) a 2
  have q := mul_le_mul_of_nonneg_right h.scale (show 0 ≤ mean m by linarith only [h.scale])
  linarith only [v,q,b.penalty_sq,h.scale]

end Ten
end

end
end EPI.Mixed.Effective
