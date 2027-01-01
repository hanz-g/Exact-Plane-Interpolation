import EPIPaperIIRadialOrderedWeights
import EPIPaperIIChordTenBlocks

/-! Successive trapezoids from the raw ratio: exact widths and all ten-point cap tests. -/

namespace BiranII.RadialCuts
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail (root_bounds)
variable {r d t b e g x y z : ℝ}

section
/-! The unique auxiliary weight realizes the prescribed doubled area, with a uniform bound. -/
def aux (A K : ℝ) := (K/A-A)/2

theorem range_A {A : ℝ} (ha : |A-(EPI.Tail.r-1)| ≤ 0.00091) :
    2.1613676 < A ∧ A < 2.1631877 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  constructor <;> linarith [root_bounds.1,root_bounds.2]

theorem aux_estimate {A K : ℝ} (ha : |A-(EPI.Tail.r-1)| ≤ 0.00091)
    (hk : |K-9| ≤ 0.00011) :
    0 < A ∧ 0 < aux A K ∧ 2*A*aux A K+A^2 = K ∧ |aux A K-1| < 0.001357 := by
  obtain ⟨hl,hu⟩ := range_A ha
  obtain ⟨hl',hu'⟩ := abs_le.mp hk
  have hp : 0 < A := by linarith
  have he : 2*A*aux A K+A^2 = K := by
    unfold aux
    field_simp
    ring
  have h₁ : 0.998643 < aux A K := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  have h₂ : aux A K < 1.001357 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  exact ⟨hp,by linarith,he,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem pair_area {A K L : ℝ} (ha : |A-(EPI.Tail.r-1)| ≤ 0.00091)
    (hk : |K-9| ≤ 0.00011) (hl : |L-9| ≤ 0.00011) :
    2*A*(aux A K+aux A L+A) = K+L := by
  linarith [(aux_estimate ha hk).2.2.1,(aux_estimate ha hl).2.2.1]

def withAux (p : ℝ) (w : Fin 9 → ℝ) : Fin 10 → ℝ := Fin.cons p w

theorem sum_withAux (p : ℝ) (w : Fin 9 → ℝ) (f : ℝ → ℝ) :
    ∑ i, f (withAux p w i) = f p + ∑ i, f (w i) := by
  rw [Fin.sum_univ_succ]
  simp only [withAux,Fin.cons_zero,Fin.cons_succ]

theorem recenter_nine {p : ℝ} {w : Fin 9 → ℝ} (hp : |p-1| < 0.001357)
    (hw : ∀ i, |w i-1| ≤ 0.00005) :
    ∑ i, (withAux p w i-(1+(p-1)/10))^2 ≤ 0.0000018019341 := by
  let c := 1+(p-1)/10
  obtain ⟨hl,hu⟩ := abs_lt.mp hp
  have h₁ : (p-c)^2 ≤ 0.0012213^2 := by
    unfold c
    nlinarith
  have h₂ (i) : (w i-c)^2 ≤ 0.0001857^2 := by
    obtain ⟨hl',hu'⟩ := abs_le.mp (hw i)
    have h : |w i-c| ≤ 0.0001857 := by
      unfold c
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have h₃ := sum_le_sum (s := univ) (fun i _ => h₂ i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃
  norm_num only [Nat.cast_ofNat] at h₃
  have he := sum_withAux p w (fun x => (x-c)^2)
  change ∑ i, (withAux p w i-c)^2 ≤ _
  rw [he]
  linarith
end

section
/-! The chordal cap applies to every actual trapezoid list, in real coordinates. -/
open EPI.Directional BiranII.Chord

theorem chord_bound {x : Fin 10 → ℝ} {c : ℝ}
    (hc : 0.999 ≤ c) (hr : 9.98 ≤ ∑ i, x i^2)
    (hv : ∑ i, (x i-c)^2 ≤ 0.0000018019341) :
    radius (unitOrder x-equalUnit) < 0.000425 := by
  have hp : 0 < c := by linarith
  have h₁ : 3.159 ≤ radius x := by
    nlinarith [radius_nonneg x,radius_sq x]
  have h₂ : 3.159 ≤ radius (fun _ : Fin 10 => c) := by
    rw [const_radius hp.le]
    nlinarith [root_bounds.1]
  let y : Fin 10 → ℝ := fun _ => c
  have hg := radial (show 0 < radius x by linarith)
    (show 0 < radius y by exact lt_of_lt_of_le (by norm_num) h₂)
  rw [radius_sq] at hg
  have hf : unitOrder y = equalUnit := constant_direction hp
  rw [hf] at hg
  have he : radius x * radius y * radius (unitOrder x-equalUnit)^2 ≤ 0.0000018019341 :=
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq hg.symm).trans hv
  have hw : 3.159^2 ≤ radius x*radius y := by
    rw [sq]
    exact mul_le_mul h₁ h₂ (by norm_num) (radius_nonneg _)
  have hu := (mul_le_mul_of_nonneg_right hw (sq_nonneg (radius (unitOrder x-equalUnit)))).trans he
  nlinarith

theorem trapezoid {A K : ℝ} {w : Fin 9 → ℝ} (ha : |A-(EPI.Tail.r-1)| ≤ 0.00091)
    (hw : ∀ i, |w i-1| ≤ 0.00005) (he : ∑ i, w i^2 = K) (hk : |K-9| ≤ 0.00011) :
    0 < A ∧ 0 < aux A K ∧ 2*A*aux A K+A^2 = K ∧
      radius (unitOrder (withAux (aux A K) w)-equalUnit) < 0.000425 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := aux_estimate ha hk
  have hd := (abs_lt.mp h₄).1
  refine ⟨h₁,h₂,h₃,chord_bound (by linarith) ?_ (recenter_nine h₄ hw)⟩
  rw [sum_withAux _ _ (fun x => x^2),he]
  nlinarith [(abs_le.mp hk).1]
end

section
/-! Each consecutive nine in the constructed order gives an actual ten-coordinate input. -/
open EPI.Directional BiranII.Chord
variable {ι : Type*} [DecidableEq ι]

def nine (S : ℕ → Finset ι) (i : ℕ) := S (i+9) \ S i

def pieceK (w : ι → ℝ) (S : ℕ → Finset ι) (i : ℕ) := mass w S (i+9)-mass w S i

def fits (w : ι → ℝ) (T : Finset ι) (A K : ℝ) : Prop :=
  0 < aux A K ∧ 2*A*aux A K+A^2 = K ∧
    ∃ e : Fin 9 ≃ ↥T, ∑ j, w (e j)^2 = K ∧
      radius (unitOrder (withAux (aux A K) (fun j => w (e j)))-equalUnit) < 0.000425

theorem one_nine {w : ι → ℝ} {S : ℕ → Finset ι} {n i : ℕ} {A : ℝ}
    (hs : chain S n) (hb : balanced (mass w S) n) (hi : i+9 ≤ n)
    (hw : ∀ j, |w j-1| ≤ 0.00005) (ha : |A-(EPI.Tail.r-1)| ≤ 0.00091) :
    fits w (nine S i) A (pieceK w S i) := by
  obtain ⟨hc,hk⟩ := local_mass hs hb hi
  let e : Fin 9 ≃ ↥(nine S i) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (nine S i)).trans hc)).symm
  let b (j : Fin 9) := w (e j)
  have he : ∑ j, b j^2 = ∑ t ∈ nine S i, w t^2 := by
    rw [sum_subtype (nine S i) (fun t => Iff.rfl) (fun t => w t^2)]
    exact e.sum_comp (fun t => w t^2)
  have ht : ∑ t ∈ nine S i, w t^2 = pieceK w S i :=
    eq_sub_of_add_eq (sum_sdiff (f := fun t => w t^2) (chain_mono hs (by omega) hi))
  have hd := he.trans ht
  have hu := trapezoid ha (w := b) (fun j => hw _) hd (by rw [← ht]; exact hk)
  exact ⟨hu.2.1,hu.2.2.1,e,hd,hu.2.2.2⟩
end

section
/-! The lower edges of the paired rectangles and remaining trapezoid fill the step exactly. -/
variable {ι : Type*}

theorem total_aux {A R : ℝ} {k : ℕ} {K : ℕ → ℝ} (hp : 0 < A)
    (he : ∀ i < 2*k+1, 2*A*aux A (K i)+A^2 = K i)
    (ht : ∑ i ∈ range (2*k+1), K i = (R+A)^2-R^2) :
    (∑ i ∈ range (2*k+1), aux A (K i))+k*A = R := by
  have hq := sum_congr (s₁ := range (2*k+1)) rfl (fun i hi => he i (mem_range.mp hi))
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,ht] at hq
  push_cast at hq
  apply mul_left_cancel₀ hp.ne'
  linarith

theorem pieces {w : ι → ℝ} {S : ℕ → Finset ι} (p q : ℕ) :
    (∑ m ∈ range q, pieceK w S (p+9*m)) =
      mass w S (p+9*q)-mass w S p := by
  have hz := sum_range_sub (fun m => mass w S (p+9*m)) q
  simp only [mul_add,mul_one,← add_assoc,Nat.mul_zero,add_zero] at hz
  exact hz

theorem width_sum [DecidableEq ι] {w : ι → ℝ} {S : ℕ → Finset ι}
    {R A : ℝ} {p k q : ℕ} (hf : q = p+9*(2*k+1))
    (hr : √(mass w S p) = R) (hd : √(mass w S q)-R = A) (ha : 0 < A)
    (ht : ∀ m < 2*k+1, fits w (nine S (p+9*m)) A (pieceK w S (p+9*m))) :
    (∑ m ∈ range (2*k+1), aux A (pieceK w S (p+9*m)))+k*A = R := by
  refine total_aux (K := fun m => pieceK w S (p+9*m)) ha
    (fun i hi => (ht i hi).2.1) ?_
  rw [pieces,← hf]
  have hx (i) : (√(mass w S i))^2 = mass w S i :=
    Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  rw [← hd,show R+(√(mass w S q)-R) = √(mass w S q) by ring,hx,← hr,hx]
end

section
/-! The full radial construction, including all nine-point lists and the exact sum of base widths. -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def stepData (w : ι → ℝ) (S : ℕ → Finset ι) (p q : ℕ) : Prop :=
  let R := √(mass w S p)
  let A := √(mass w S q)-R
  0 < A ∧ |A-(EPI.Tail.r-1)| ≤ 0.00091 ∧
    ∃ k : ℕ, q = p+9*(2*k+1) ∧
      (∀ m < 2*k+1, fits w (nine S (p+9*m)) A (pieceK w S (p+9*m))) ∧
      (∑ m ∈ range (2*k+1), aux A (pieceK w S (p+9*m)))+k*A = R

theorem successive {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i j, w i ≤ 1.00005*w j) (hm : ∑ i, w i^2 = (Fintype.card ι : ℝ))
    (hc : 570000000 ≤ Fintype.card ι) (hn : Fintype.card ι%9 = 1) :
    ∃ (S : ℕ → Finset ι) (l : ℕ) (f : ℕ → ℕ),
      chain S (Fintype.card ι) ∧ balanced (mass w S) (Fintype.card ι) ∧
      6416 ≤ l ∧ f 0 = 100000000 ∧ f l = Fintype.card ι ∧
      ∀ j < l, stepData w S (f j) (f (j+1)) := by
  obtain ⟨S,l,f,hs,hb,hl,hf,he,ht⟩ := ordinary hw h hm hc hn
  have hbound (j : ℕ) (hj : j ≤ l) : f j ≤ Fintype.card ι := by
    suffices hx : f j ≤ f l by omega
    have hle : ∀ i ≤ l, j ≤ i → f j ≤ f i := by
      intro i hi hz
      induction hz with
      | refl => exact le_rfl
      | @step i ha ih =>
        obtain ⟨k,hk⟩ := (ht i (by omega)).1
        have hd := ih (by omega)
        exact hd.trans (show f i ≤ f (i+1) by rw [hk]; omega)
    exact hle l le_rfl hj
  refine ⟨S,l,f,hs,hb,hl,hf,he,?_⟩
  intro j hj
  obtain ⟨⟨k,hk⟩,ha⟩ := ht j hj
  have hp := lt_trans (by norm_num : (0:ℝ) < 2.1613676) (range_A ha).1
  have hc' := hbound (j+1) hj
  have ht' (m : ℕ) (hm' : m < 2*k+1) :=
    one_nine (i := f j+9*m) hs hb (by omega) (weight_range hw h hm).1 ha
  exact ⟨hp,ha,k,hk,ht',width_sum hk rfl rfl hp ht'⟩
end

section
/-! From the raw ratio hypothesis, with no normalization or ordering assumed. -/
variable {ι : Type*} [Fintype ι]

theorem normalized {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hc : 0 < Fintype.card ι) :
    ∃ c : ℝ, 0 < c ∧ ∑ i, (c*u i)^2 = (Fintype.card ι : ℝ) := by
  have ht : 0 < ∑ i, u i^2 :=
    sum_pos (fun i _ => pow_pos (hu i) _) (card_pos.mp (by rw [card_univ]; exact hc))
  have h : (0:ℝ) < Fintype.card ι := by exact_mod_cast hc
  let t := (Fintype.card ι : ℝ) / ∑ i, u i^2
  have hp : 0 < t := div_pos h ht
  refine ⟨√t,Real.sqrt_pos.2 hp,?_⟩
  simp only [mul_pow,Real.sq_sqrt hp.le,← mul_sum]
  exact div_mul_cancel₀ _ ht.ne'

theorem of_ratio [DecidableEq ι] {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (h : ∀ i j, u i ≤ 1.00005*u j) (hc : 570000000 ≤ Fintype.card ι)
    (hn : Fintype.card ι%9 = 1) :
    ∃ (c : ℝ) (S : ℕ → Finset ι) (l : ℕ) (f : ℕ → ℕ),
      0 < c ∧ (∑ i, (c*u i)^2 = (Fintype.card ι : ℝ)) ∧
      chain S (Fintype.card ι) ∧ balanced (mass (fun i => c*u i) S) (Fintype.card ι) ∧
      6416 ≤ l ∧ f 0 = 100000000 ∧ f l = Fintype.card ι ∧
      ∀ j < l, stepData (fun i => c*u i) S (f j) (f (j+1)) := by
  obtain ⟨c,hc',he⟩ := normalized hu (by omega)
  have h' (i j) : c*u i ≤ 1.00005*(c*u j) := by
    linarith [mul_le_mul_of_nonneg_left (h i j) hc'.le]
  obtain ⟨S,l,f,ht⟩ := successive (w := fun i => c*u i) (fun i => mul_pos hc' (hu i)) h' he hc hn
  exact ⟨c,S,l,f,hc',he,ht⟩
end

end
end BiranII.RadialCuts
