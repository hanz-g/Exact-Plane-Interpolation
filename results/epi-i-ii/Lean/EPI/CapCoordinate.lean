import EPI.AsymptoticCone

/-! A supporting vector proves 3 times each coordinate is strictly below 1 already in dimension 35. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

variable {D : Type*} [Fintype D] {x : D → ℝ}

structure Inside (x : D → ℝ) : Prop where
  sphere : countSq x = 1
  high : Real.sqrt ((Fintype.card D:ℝ)-1) < ∑ j, x j

theorem support (h : Inside x) (w : D → ℝ) : ∑ j, w j * x j ≤ Real.sqrt (countSq w) := by
  apply Real.le_sqrt_of_sq_le
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
  change _ ≤ countSq w * countSq x at t
  rwa [h.sphere,mul_one] at t

theorem support_lt (h : Inside x) (w : D → ℝ) (e : countSq w ≤ Fintype.card D - (1:ℝ)) :
    ∑ j, w j * x j < ∑ j, x j :=
  (support h w).trans_lt ((Real.sqrt_le_sqrt e).trans_lt h.high)

theorem indicator [DecidableEq D] (i : D) (a : ℝ) :
    countSq (fun j => 1 + if j = i then a else 0) = (Fintype.card D : ℝ) + 2*a + a^2 := by
  have b (j : D) :
      ((1:ℝ) + if j = i then a else 0)^2 = 1 + if j = i then 2*a+a^2 else 0 := by
    split <;> ring
  simp [countSq,b,Finset.sum_add_distrib,add_assoc]

theorem coordinate (h : Inside x) (i : D) (a : ℝ) :
    (∑ j, x j) + a*x i ≤ Real.sqrt (Fintype.card D + 2*a + a^2) := by
  classical
  have t := support h (fun j => 1 + if j = i then a else 0)
  rw [indicator] at t
  simpa only [add_mul,one_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using t

theorem positive (h : Inside x) (i : D) : 0 < x i := by
  have c := coordinate h i (-1)
  rw [show (Fintype.card D:ℝ)+2*(-1)+(-1)^2 = Fintype.card D-1 by ring] at c
  linarith [h.high]

theorem third (h : Inside x) (n : 35 ≤ Fintype.card D) (i : D) : 3*x i < 1 := by
  have e : (35:ℝ) ≤ Fintype.card D := by exact_mod_cast n
  have b : (583:ℝ)/100 ≤ Real.sqrt (Fintype.card D - 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have s := Real.sq_sqrt (show 0 ≤ (Fintype.card D : ℝ) - 1 by linarith)
  have w : Real.sqrt (Fintype.card D + 2 * (17/16) + (17/16)^2) ≤
      Real.sqrt (Fintype.card D - 1) + 17/48 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  linarith [h.high,coordinate h i (17/16)]

end Cap

end
end EPI.Quartet.Asymptotic
