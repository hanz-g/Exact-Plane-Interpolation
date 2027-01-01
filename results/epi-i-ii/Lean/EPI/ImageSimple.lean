import EPI.ImageSingular

/-! Each of the twenty conductor factors is simple along its chosen parameter chart. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

theorem in_chart (x : Point K) (i : Branch) :
    wedge (run i) (branch x i) ≠ 0 := by
  rcases i with ⟨_|i,b⟩ <;> cases b <;> simp [wedge,run,branch]

theorem vanish_self (a : Fin 2 → K) : eval a (vanishAt a) = 0 := by
  rw [vanishing,wedge,mul_comm,sub_self]

theorem diff_sub {n : ℕ} (a u : Fin n → K) (p q : H n K) :
    diff a (p-q) u = diff a p u - diff a q u := by
  simp [diff,mul_sub,sum_sub_distrib]

theorem diff_vanish (a b u : Fin 2 → K) :
    diff a (vanishAt b) u = wedge u b := by
  rw [vanishAt,diff_sub,diff_mul,diff_mul,diff_x,diff_x,eval_C,eval_C]
  have c (z : K) : diff a (C z) u = 0 := by simp [diff]
  rw [c,c,wedge]
  ring

theorem conductor_simple (o : Marked.Open x) (i : Branch) :
    diff (branch x i) (conductor x) (run i) ≠ 0 := by
  rw [conductor,← mul_prod_erase _ _ (mem_univ i),diff_mul,vanish_self,
    zero_mul,zero_add,diff_vanish,map_prod]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j h => by
    rw [vanishing]
    exact (branch_sep o).distinct i j (mem_erase.mp h).1.symm) (in_chart x i)

end
end EPI.Incidence.Image
