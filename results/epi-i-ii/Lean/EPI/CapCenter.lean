import EPI.CapSorted

/-! Two short Cauchy estimates for the cap. Center at the orthogonal projection of the constant vector. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap
variable {D : Type*} [Fintype D] {x : D → ℝ}

theorem centered (h : Inside x) :
    countSq (fun i => (∑ j, x j) * x i - 1) < 1 := by
  let s := ∑ j, x j
  have a : s^2 + 1 > (Fintype.card D:ℝ) := by
    have y : 0 < s := (Real.sqrt_nonneg _).trans_lt h.high
    have g := (Real.sqrt_lt' y).mp h.high
    linarith
  have b (i : D) : (s*x i - 1)^2 = s^2*x i^2 - 2*s*x i + 1 := by ring
  change (∑ i, (s*x i - 1)^2) < 1
  simp only [b,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  change s^2*countSq x - 2*s*s + _ < 1
  rw [h.sphere]
  linarith

theorem centered_coordinate (h : Inside x) (i : D) :
    0 < (∑ j, x j)*x i ∧ (∑ j, x j)*x i < 2 := by
  have t := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun k => ((∑ j, x j)*x k - 1)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have c := lt_of_le_of_lt t (centered h)
  constructor <;> nlinarith [sq_nonneg ((∑ j, x j)*x i),sq_nonneg ((∑ j, x j)*x i-2)]

theorem strict_exclusion (h : Inside x) (v : D → ℝ) (e : countSq v = 4)
    (t : ∑ j, v j = -2) : ∑ j, v j*x j < 0 := by
  let s := ∑ j, x j
  have a : 0 < s := (Real.sqrt_nonneg _).trans_lt h.high
  let w := fun i => s*x i - 1
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  change _ ≤ countSq v * countSq w at b
  rw [e] at b
  have u : countSq w < 1 := centered h
  have g : ∑ j, v j*w j < 2 := by nlinarith
  have k (i : D) : v i * w i = s*(v i * x i)-v i := by dsimp [w];ring
  simp only [k,Finset.sum_sub_distrib,← Finset.mul_sum,t] at g
  apply (mul_lt_mul_iff_right₀ a).mp
  linarith

theorem sharp (h : Inside x) (n : 2 ≤ Fintype.card D) (i : D) :
    (Fintype.card D:ℝ)*x i < 2*Real.sqrt (Fintype.card D-1) := by
  classical
  let r : ℝ := Real.sqrt (Fintype.card D-1)
  have a : (2:ℝ) ≤ Fintype.card D := by exact_mod_cast n
  have t := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_erase_eq_sub (Finset.mem_univ i)] at t
  have d : ∑ j, x j ^ 2 = 1 := h.sphere
  rw [d] at t
  have p : 1 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have w : x i ≤ 1 := by
    have u := Finset.single_le_sum (f:=fun j => x j^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  have b : r^2 = (Fintype.card D:ℝ)-1 := Real.sq_sqrt (by linarith)
  have g : r - x i < (∑ j, x j)-x i := by have y : r < ∑ j, x j := h.high; linarith
  have k := (sq_lt_sq₀ (by linarith : 0 ≤ r-x i) (by linarith : 0 ≤ (∑ j, x j)-x i)).mpr g
  apply (mul_lt_mul_iff_left₀ (positive h i)).mp
  change (Fintype.card D:ℝ)*x i * x i < 2*r*x i
  nlinarith

end Cap

end
end EPI.Quartet.Asymptotic
