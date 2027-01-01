import EPIPaperIIUpperTailWitnesses

/-! A quadratic rescaling bound by double counting, with arbitrary real parameters. -/

namespace BiranII.UpperTail
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {x w m : ι → ℝ} {C L D a t : ℝ}

section
/-! Double-count actual deficient labels. A single common deficiency pays the entire boundary loss. -/
omit [Fintype ι] in
theorem count_pairs (s u : Finset ι) (p : ι → ι → Prop) [DecidableRel p] {a b : ℝ}
    (hl : ∀ i ∈ s, a ≤ ((u.filter (p i)).card:ℝ))
    (hu : ∀ j ∈ u, ((s.filter (fun i => p i j)).card:ℝ) ≤ b) :
    a * s.card ≤ b * u.card := by
  have hs := sum_le_sum (s := s) hl
  have ht := sum_le_sum (s := u) hu
  rw [sum_const,nsmul_eq_mul,mul_comm] at hs
  rw [sum_const,nsmul_eq_mul,mul_comm] at ht
  have he : (∑ i ∈ s, ((u.filter (p i)).card:ℝ)) =
      ∑ j ∈ u, ((s.filter (fun i => p i j)).card:ℝ) := by
    simp only [← sum_boole]
    rw [sum_comm]
  exact (hs.trans_eq he).trans ht

theorem common {s : Finset ι} (hc : 0 < C) (hp : 0 < L)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w j ≤ m j) (hu : ∀ j, m j ≤ D*w j)
    (hw' : passes w L) (ht : ∀ i ∈ s, t ≤ m i) (hb : ∀ i ∈ s, bad m C i)
    (hr : ∀ i ∈ s, bad w L i) :
    (L-C*D^2)*s.card ≤ ((tail m t).card:ℝ) := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · rw [hs,card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨i,hi,h⟩ := exists_min_image s w hs
  have hl' : s ⊆ (tail w (w i)).filter (bad w L) :=
    fun j hj => mem_filter.mpr ⟨in_tail.mpr (h j hj),hr j hj⟩
  have he := ((mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hl')) hp.le).trans
      (hw' (w i) (hw i))).trans (reference_size hc hw hl hu (hb i hi) (ht i hi))
  have hn : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hs
  have hd : 0 ≤ C*D^2 := by positivity
  linarith only [he,mul_le_mul_of_nonneg_left hn hd]

theorem others {s : Finset ι} {k : ℕ} (hc : 0 < C) (hd : 0 < D) (hk : D ≤ 2^k)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w j ≤ m j) (hu : ∀ j, m j ≤ D*w j)
    (ht : ∀ i ∈ s, t ≤ m i) (hb : ∀ i ∈ s, bad m C i)
    (hr : ∀ i ∈ s, ¬bad w L i) :
    (L-C*D^2)*s.card ≤ (4*C*k)*(tail m t).card :=
  count_pairs (a := L-C*D^2) (b := 4*C*k) s (tail m t) (fun i j => w j ≤ w i ∧ m i < m j)
    (fun i hi => witnesses hc hw hl hu (hb i hi) (hr i hi) (ht i hi))
    (fun j _ => frequency (j := j) hc hd hk hw hl hu hb)
end

section
/-! Transfer the entire upper-tail criterion through independent multiplicative changes of a real list. -/
theorem balance_counts {N u v k : ℝ} (hc : 0 < C) (hk : 0 ≤ k)
    (hs : C*D^2+C*(1+4*C*k) ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : (L-C*D^2)*u ≤ N) (hb : (L-C*D^2)*v ≤ (4*C*k)*N) :
    C*(u+v) ≤ N := by
  have hl : C*(1+4*C*k) ≤ L-C*D^2 := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 1+4*C*k by positivity)
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hl (add_nonneg hu hv)]

theorem transfer {k : ℕ} (hc : 0 < C) (hd : 0 < D) (hk : D ≤ 2^k)
    (hs : C*D^2+C*(1+4*C*k) ≤ L)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ m i) (hu : ∀ i, m i ≤ D*w i)
    (hp : passes w L) : passes m C := by
  have hp' : 0 < L := lt_of_lt_of_le (by positivity) hs
  intro t ht
  let s := (tail m t).filter (bad m C)
  have hm (i) (hi : i ∈ s) := in_tail.mp (mem_filter.mp hi).1
  have hb (i) (hi : i ∈ s) := (mem_filter.mp hi).2
  have h₁ := common (s := s.filter (bad w L)) hc hp' hw hl hu hp
    (fun i hi => hm _ (mem_filter.mp hi).1)
    (fun i hi => hb _ (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have h₂ := others (s := s.filter (fun i => ¬ bad w L i)) hc hd hk hw hl hu
    (fun i hi => hm _ (mem_filter.mp hi).1)
    (fun i hi => hb _ (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  change C*(s.card:ℝ) ≤ _
  rw [← split_size s (bad w L)]
  exact balance_counts hc (Nat.cast_nonneg _) hs (by positivity) (by positivity) h₁ h₂

theorem passes_mono (hp : passes x L) (hc : 0 < C) (hl : C ≤ L) : passes x C := by
  intro t ht
  have hs : (tail x t).filter (bad x C) ⊆ (tail x t).filter (bad x L) := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right hl (sq_nonneg _))⟩
  exact (mul_le_mul hl (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _) (hc.le.trans hl)).trans
    (hp _ ht)
end

section
/-! Explicit quadratic growth from any test at D=1, with no dependence on a grouping construction. -/
theorem pow_ge_step (k : ℕ) : (k:ℝ)+1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem transfer_any (hc : 0 < C) (hd : 1 ≤ D)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ m i) (hu : ∀ i, m i ≤ D*w i)
    (hp : passes w (C*D^2+C*(1+4*C*D))) : passes m C := by
  have h : 0 < D := by linarith
  have hk : D ≤ 2^⌊D⌋₊ := (Nat.lt_floor_add_one D).le.trans (pow_ge_step _)
  refine transfer hc h hk ?_ hw hl hu hp
  linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le h.le) (sq_nonneg C)]

theorem quadratic_bound (hc : 0 < C) (hd : 1 ≤ D)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ m i) (hu : ∀ i, m i ≤ D*w i)
    (hp : passes w ((2*C+4*C^2)*D^2)) : passes m C := by
  have h : 0 < D := by linarith
  apply transfer_any hc hd hw hl hu
  apply passes_mono hp (by positivity)
  have h₁ : 1 ≤ D^2 := by nlinarith
  have h₂ : D ≤ D^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)]

theorem from_unchanged {P : (ι → ℝ) → Prop}
    (hc : 0 < C)
    (test : ∀ v : ι → ℝ, (∀ i, 0 < v i) → passes v C → P v)
    (hd : 1 ≤ D) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ m i) (hu : ∀ i, m i ≤ D*w i)
    (hp : passes w ((2*C+4*C^2)*D^2)) : P m :=
  test m (fun i => (hw i).trans_le (hl i)) (quadratic_bound hc hd hw hl hu hp)
end

section
/-! Rescale the reference weights, retaining ties and the same numerical criterion. -/
theorem scale_bad (ha : 0 < a) (i : ι) :
    bad (fun j => a*x j) C i ↔ bad x C i := by
  have h : below (fun j => a*x j) i = below x i := by
    ext j
    rw [in_below,in_below]
    exact mul_le_mul_iff_right₀ ha
  unfold bad
  rw [h]
  simp only [mul_pow,← mul_sum]
  rw [mul_left_comm C (a^2)]
  exact mul_lt_mul_iff_right₀ (sq_pos_of_pos ha)

theorem scale (ha : 0 < a) (hp : passes x C) :
    passes (fun j => a*x j) C := by
  intro t ht
  have he : tail (fun j => a*x j) t = tail x (t/a) := by
    ext j
    rw [in_tail,in_tail,div_le_iff₀ ha,mul_comm]
  have hb : bad (fun j => a*x j) C = bad x C := by
    funext i
    exact propext (scale_bad ha i)
  rw [he,hb]
  exact hp _ (div_pos ht ha)

theorem equal_reference {a : ℝ} (hc : C ≤ Fintype.card ι) :
    passes (fun _ : ι => a) C := by
  intro t _
  have h (j : ι) : ¬bad (fun _ : ι => a) C j := by
    have he : below (fun _ : ι => a) j = univ := by ext; simp [in_below]
    rw [bad,he,sum_const,card_univ,nsmul_eq_mul,not_lt]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have ht : (tail (fun _ : ι => a) t).filter (bad (fun _ => a) C) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun i hi => h i (mem_filter.mp hi).2)
  rw [ht,card_empty,Nat.cast_zero,mul_zero]
  exact Nat.cast_nonneg _
end

end
end BiranII.UpperTail
