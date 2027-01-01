import EPI.PlaneProduct
import EPI.GenericOrder
import Mathlib.Analysis.Real.Sqrt

/-! I, Proposition 9.2. An empty test system at degree t gives
an explicit bound against every effective curve, by multiplying
a putative residual section by a fixed power of that curve. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w : ι → ℝ}

def positive (p : ι → K × K) (w : ι → ℝ) : Prop :=
  ∀ (b : ι → ℕ) (d : ℕ), 0 < planeDim b p (d+1) → (∑ i, w i * b i) ≤ d

def outward (w : ι → ℝ) (t : ℕ) (i : ι) : ℕ := ⌊(t:ℝ)*w i⌋₊ + 2

def tests (p : ι → K × K) (w : ι → ℝ) : Prop :=
  ∀ M : ℕ, ∃ t ≥ M, planeDim (outward w t) p (t+1) = 0

omit [Fintype ι] in
theorem subtract_power (z : planeDim m p (t+1) = 0)
    (h : 0 < planeDim b p (d+1)) (k : ℕ) (l : k*d ≤ t) :
    planeDim (fun i => m i - k*b i) p (t-k*d+1) = 0 := by
  have u : 0 < planeDim (fun i => k*b i) p (k*d+1) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      PlaneProduct.product (fun _ : Fin k => b) (fun _ => d) (fun _ => h)
  by_contra! e
  have v := Nat.pos_of_ne_zero e
  have r := PlaneProduct.product
    (fun j : Fin 2 => fun i => if j=0 then k*b i else m i - k*b i)
    (fun j => if j=0 then k*d else t-k*d) (p:=p) (by
      intro j
      split <;> first | exact u | exact v)
  simp only [Fin.sum_univ_two,↓reduceIte,one_ne_zero,Nat.add_sub_of_le l] at r
  have a := planeDim_anti (t+1) p
    (show m ≤ fun i => k*b i + (m i-k*b i) by intro i; dsimp; omega)
  exact (r.trans_le a).ne' z

theorem jet_double (m : ι → ℕ) :
    2 * jetLength m = ∑ i, m i * (m i+1) := by
  simp only [jetLength,Finset.mul_sum,tri_double]

theorem count (z : planeDim m p (t+1) = 0) :
    ((t:ℝ)+1)*(t+2) ≤ ∑ i, (m i:ℝ)*(m i+1) := by
  have g := space_lower m p (t+1)
  have a := Nat.mul_le_mul_left 2 (show tri (t+1) ≤ jetLength m by omega)
  rw [jet_double,tri_double] at a
  exact_mod_cast a

theorem local_bound {x : ℝ} {a n : ℕ} (h : 0 ≤ x) (l : (a:ℝ) ≤ x+2) :
    ((a-n:ℕ):ℝ)*(((a-n:ℕ):ℝ)+1) ≤
      x^2 - 2*x*n + (n:ℝ)^2 + 5*x + 6 := by
  rcases le_total a n with g|g
  · rw [Nat.sub_eq_zero_of_le g,Nat.cast_zero,zero_mul]
    nlinarith [sq_nonneg (x-(n:ℝ))]
  rw [Nat.cast_sub g]
  have u : 0 ≤ (a:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast g)
  have j : (a:ℝ)-n ≤ x+2-n := by linarith
  have r := mul_le_mul j (add_le_add_left j (1:ℝ)) (by linarith) (by linarith)
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem global_bound (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1)
    (l : ∀ i, (m i:ℝ) ≤ t*w i+2) (b : ι → ℕ) :
    (∑ i, ((m i-b i:ℕ):ℝ)*(((m i-b i:ℕ):ℝ)+1)) ≤
      (t:ℝ)^2 - 2*t*(∑ i, w i*b i) + (∑ i, (b i:ℝ)^2) +
        5*t*(∑ i, w i) + 6*(Fintype.card ι:ℝ) := by
  refine le_trans (Finset.sum_le_sum (fun i _ => local_bound (n:=b i)
    (mul_nonneg (Nat.cast_nonneg _) (u i)) (l i))) ?_
  simp only [mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,← mul_assoc,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [mul_assoc,← Finset.mul_sum,s]
  ring_nf
  exact le_rfl

theorem finite_test (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1)
    (l : ∀ i, (m i:ℝ) ≤ t*w i+2) (e : planeDim m p (t+1) = 0)
    (h : 0 < planeDim b p (d+1)) (k : ℕ) (g : k*d ≤ t) :
    (t:ℝ) * (2*k*((∑ i, w i*b i)-d)+3-5*(∑ i, w i)) ≤
      (∑ i, ((k:ℝ)*b i)^2) + 6*(Fintype.card ι:ℝ) + 3*k*d := by
  have y := (count (subtract_power e h k g)).trans (global_bound u s l (fun i => k*b i))
  rw [Nat.cast_sub g] at y
  simp only [Nat.cast_mul,mul_left_comm (w _) (k:ℝ),← Finset.mul_sum] at y
  nlinarith only [y,sq_nonneg ((k:ℝ)*d)]

omit [Fintype ι] in
theorem outward_lt (u : ∀ i, 0 ≤ w i) (t : ℕ) (i : ι) :
    t*w i+1 < (outward w t i:ℝ) ∧ (outward w t i:ℝ) ≤ t*w i+2 := by
  simp only [outward,Nat.cast_add,Nat.cast_ofNat]
  constructor
  · linarith [Nat.lt_floor_add_one ((t:ℝ)*w i)]
  · linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg t) (u i))]

theorem positive_of_tests (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1)
    (q : tests p w) : positive p w := by
  intro b d h
  by_contra! l
  obtain ⟨k,a⟩ := exists_nat_gt ((5*(∑ i, w i)-3)/(2*((∑ i, w i*b i)-d)))
  have c : 0 < 2*(k:ℝ)*((∑ i, w i*b i)-d)+3-5*(∑ i, w i) := by
    rw [div_lt_iff₀ (by linarith)] at a
    linarith
  obtain ⟨M,z⟩ := exists_nat_gt (((∑ i, ((k:ℝ)*b i)^2) +
    6*(Fintype.card ι:ℝ) + 3*k*d)/(2*(k:ℝ)*((∑ i, w i*b i)-d)+3-5*(∑ i, w i)))
  obtain ⟨t,j,e⟩ := q (max M (k*d))
  obtain ⟨i,g⟩ := max_le_iff.mp j
  have y := finite_test u s (fun r => (outward_lt u t r).2) e h k g
  exact ((div_lt_iff₀ c).mp (z.trans_le (Nat.cast_le.mpr i))).not_ge y

end
end EPI.Directional
