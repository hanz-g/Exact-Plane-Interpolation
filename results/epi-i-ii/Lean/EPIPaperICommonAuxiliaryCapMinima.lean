import EPIPaperICommonAuxiliaryRadii

/-! Exact integer angle tests, least total and squared norm, and uniqueness in the second ball. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! Integer membership tests for the two smaller angular caps. -/
theorem chord_compare (p : ∀ i, 0 < q i) {a : ℝ} (u : 0 ≤ a) (v : a ≤ 1) :
    angle q ≤ a ↔
      10*((∑ i,q i^2:ℕ):ℝ)*(1-a^2/2)^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 := by
  have x := positive_norm p
  have t := Effective.Ten.distance ((actual_scale q).1.symm ▸ x :
    0 < Effective.Ten.norm (signed q))
  rw [(actual_scale q).1,(actual_scale q).2.1,(actual_scale q).2.2] at t
  have g : angle q ≤ a ↔ radius (realOrders q)*(1-a^2/2) ≤ EPI.Tail.r * average q := by
    rw [← sq_le_sq₀ (show 0 ≤ angle q from radius_nonneg _) u,← mul_le_mul_iff_right₀ (sq_pos_of_pos x),t]
    constructor
    · intro c
      apply (mul_le_mul_iff_right₀ x).mp
      linarith only [c]
    exact fun c => by linarith only [mul_le_mul_of_nonneg_left c x.le]
  have h : 0 ≤ 1-a^2/2 := by nlinarith
  have z : 0 ≤ average q := by unfold average; positivity
  rw [g,← sq_le_sq₀ (mul_nonneg x.le h) (mul_nonneg root_pos.le z),
    mul_pow,mul_pow,sum_square_radius,EPI.Tail.square,average,← Nat.cast_sum]
  constructor <;> intro y <;> linarith only [y]

theorem chord_first (p : ∀ i, 0 < q i) :
    angle q ≤ 0.000002 ↔
      10 * (∑ i, q i^2) * 499999999999^2 ≤ (∑ i, q i)^2 * 500000000000^2 := by
  rw [chord_compare p (by norm_num) (by norm_num)]
  exact_mod_cast (show 10*((∑ i,q i^2:ℕ):ℝ)*(1-(0.000002:ℝ)^2/2)^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 ↔
    10 * ((∑ i,q i^2:ℕ):ℝ) * 499999999999^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 * 500000000000^2 from
    by constructor <;> intro h <;> linarith only [h])

theorem chord_second (p : ∀ i, 0 < q i) :
    angle q ≤ 0.0003 ↔
      10 * (∑ i, q i^2) * 199999991^2 ≤ (∑ i, q i)^2 * 200000000^2 := by
  rw [chord_compare p (by norm_num) (by norm_num)]
  exact_mod_cast (show 10*((∑ i,q i^2:ℕ):ℝ)*(1-(0.0003:ℝ)^2/2)^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 ↔
    10 * ((∑ i,q i^2:ℕ):ℝ) * 199999991^2 ≤ ((∑ i,q i:ℕ):ℝ)^2 * 200000000^2 from
    by constructor <;> intro h <;> linarith only [h])
end

section
/-! Least total and least squared norm of a nonconstant positive list in the second of these caps. -/
theorem integral_spread (n : Varied q) : (∑ i,q i)^2 + 9 ≤ 10 * ∑ i, q i^2 := by
  have n' : ∃ i k, signed q i ≠ signed q k := by
    obtain ⟨i,k,u⟩ := n
    exact ⟨i,k,by unfold signed;exact_mod_cast u⟩
  have t := Effective.Ten.discrete n'
  rw [Effective.Ten.mass,(actual_scale q).1,(actual_scale q).2.1,
    sum_square_radius,average,← Nat.cast_sum] at t
  exact_mod_cast (show ((∑ i,q i:ℕ):ℝ)^2 + 9 ≤ 10 * ((∑ i,q i^2:ℕ):ℝ) by linarith only [t])

theorem least_second (p : ∀ i, 0 < q i) (n : Varied q) (a : angle q ≤ 0.0003) :
    10001 ≤ ∑ i, q i ∧ 10002001 ≤ ∑ i, q i^2 := by
  have h := (chord_second p).mp a
  have k := integral_spread n
  norm_num at h
  have t : 10001 ≤ ∑ i, q i := by
    by_contra! y
    have u := Nat.pow_le_pow_left (Nat.le_of_lt_succ y) 2
    norm_num at u
    omega
  have u := Nat.pow_le_pow_left t 2
  norm_num at u
  exact ⟨t,by omega⟩

theorem least_second_iff (p : ∀ i, 0 < q i) (n : Varied q) (a : angle q ≤ 0.0003) :
    (∑ i, q i = 10001) ↔ (∑ i, q i^2 = 10002001) := by
  obtain ⟨s,t⟩ := least_second p n a
  have h := (chord_second p).mp a
  constructor
  · intro y
    rw [y] at h
    norm_num at h
    omega
  intro y
  by_contra u
  have f := Nat.pow_le_pow_left (show 10002 ≤ ∑ i,q i by omega) 2
  norm_num at f
  have k := integral_spread n
  omega
end

section
/-! The smallest nonconstant list in the second ball is covered even though its norm is not integral. -/
def first_second : TenOrders := fun i => if i = 0 then 1001 else 1000

theorem first_values :
    (∀ i, 0 < first_second i) ∧ Varied first_second ∧
      ∑ i,first_second i = 10001 ∧ ∑ i,first_second i^2 = 10002001 := by
  refine ⟨fun i => by unfold first_second;split <;> decide,⟨0,1,by decide⟩,?_,?_⟩ <;>
    norm_num [Fin.sum_univ_succ,first_second]

theorem first_second_range :
    0.000002 < angle first_second ∧ angle first_second ≤ 0.0003 ∧
    ¬RangeB first_second := by
  obtain ⟨p,_,s,t⟩ := first_values
  have f : 0.000002 < angle first_second := by
    rw [← not_le,chord_first p,s,t]
    norm_num
  refine ⟨f,?_,?_⟩
  · rw [chord_second p,s,t]
    norm_num
  have c : average first_second = 1000.1 := by rw [average,← Nat.cast_sum,s];norm_num
  have m := sum_square_radius first_second
  rw [t] at m
  norm_num at m
  have b : radius (realOrders first_second) < 3163 := by
    nlinarith only [m,radius_nonneg (realOrders first_second)]
  have a : 3162 < radius (realOrders first_second) := by
    nlinarith only [m,radius_nonneg (realOrders first_second)]
  rintro (h|⟨_,h|h|⟨r,h⟩⟩)
  · exact f.not_ge h
  · linarith only [c,h]
  · linarith only [b,h]
  rw [h] at a b
  have y : 3162 < r := by exact_mod_cast a
  have z : r < 3163 := by exact_mod_cast b
  omega

theorem first_second_exact (s : MixedStrip .large) (d : ℕ) : Formula first_second d := by
  obtain ⟨p,_,_,t⟩ := first_values
  apply s.square_window (l:=3162) p (le_trans first_second_range.2.1 (by norm_num [Row.rho]))
  · rw [t]; norm_num
  norm_num [Fin.sum_univ_succ,first_second]
end

section
/-! Rigidity of equality in the minimum by the consecutive-integer product. -/
theorem minimum_unique (s : ∑ i,q i = 10001) (t : ∑ i,q i^2 = 10002001) :
    ∃ k, ∀ i, q i = if i=k then 1001 else 1000 := by
  have h₁ : ∑ i,(q i:ℤ) = 10001 := by exact_mod_cast s
  have h₂ : ∑ i,(q i:ℤ)^2 = 10002001 := by exact_mod_cast t
  let f (i : Ten) := (q i:ℤ)^2+1001000-2001*(q i:ℤ)
  have a (i : Ten) : f i = ((q i:ℤ)-1001)*(q i-1000:ℤ) := by unfold f;ring
  have b (i : Ten) : 0 ≤ f i := by
    rw [a]
    rcases le_or_gt (q i) 1000 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have z : ∑ i,f i = 0 := by
    unfold f
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,h₁,h₂,sum_const,card_univ,Fintype.card_fin]
    norm_num
  have r (i : Ten) : q i = 1000 ∨ q i = 1001 := by
    have u := (sum_eq_zero_iff_of_nonneg (fun i _ => b i)).mp z i (mem_univ i)
    rw [a,mul_eq_zero] at u
    omega
  let S := univ.filter (fun i => q i = 1001)
  have w : ∑ i, q i = 10000 + S.card := by
    calc
      _ = ∑ i : Ten, (1000 + if q i = 1001 then 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rcases r i with y|y <;> simp [y]
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp [S]
  obtain ⟨k,hk⟩ := card_eq_one.mp (show S.card = 1 by omega)
  refine ⟨k,fun i => ?_⟩
  have b : q i = 1001 ↔ i=k := by
    have z : i ∈ S ↔ i=k := by simp [hk]
    simpa only [S,mem_filter,mem_univ,true_and] using z
  split <;> have := r i <;> grind
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
