import EPI.CapCoordinate

/-! A four-coordinate supporting vector, and the exact excess in the two chambers. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

variable {J I : Type*} [Fintype J] [Fintype I] {x : Input J I}


def row (x : Input J I) (i : I) : Fin 4 → ℝ := fun j => x (.inr (i,j))

def test [DecidableEq I] (J : Type*) (i : I) : Input J I :=
  Sum.elim (fun _ => 1) (fun p => if p.1 = i then (if p.2 = 0 then 3/2 else 1/2) else 1)

theorem test_cost [DecidableEq I] (J : Type*) [Fintype J] (i : I) :
    countSq (test J i) = (Fintype.card (Labels J I):ℝ) - 1 := by
  have b (j : I) : (∑ k, test J i (.inr (j,k)) ^ 2) = 4 - (if j = i then 1 else 0) := by
    by_cases e : j = i <;> norm_num [Fin.sum_univ_succ,test,e]
  simp only [countSq,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,b]
  simp [test,Finset.sum_sub_distrib]
  ring

theorem strict_four (h : Inside x) (i : I) :
    row x i 0 < row x i 1 + row x i 2 + row x i 3 := by
  classical
  have w := support_lt h _ (test_cost J i).le
  have b (j : I) : (∑ k, test J i (.inr (j,k))*x (.inr (j,k))) =
      (∑ k, x (.inr (j,k))) + (if j = i then
      (row x i 0 - row x i 1 - row x i 2 - row x i 3)/2 else 0) := by
    by_cases e : j = i
    · subst j
      simp [test,row,Fin.sum_univ_succ]
      ring
    · simp [test,e]
  simp only [Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,b,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at w
  have a (j : J) : test J i (.inl j) = 1 := rfl
  simp only [a,one_mul] at w
  linarith

def OrderedRows (x : Input J I) := ∀ i, Antitone (row x i)

omit [Fintype J] [Fintype I] in
theorem row_bounds (e : OrderedRows x) (i : I) :
    2 * spread (transform x) i ≤ 3 * (row x i 0 - row x i 3) ∧
    excess (transform x) i =
      min (2 * row x i 3) (row x i 1 + row x i 2 + row x i 3 - row x i 0) := by
  let p := row x i 0
  let q := row x i 1
  let a := row x i 2
  let b := row x i 3
  have c : q ≤ p := e i (by decide)
  have d : a ≤ q := e i (by decide)
  have g : b ≤ a := e i (by decide)
  change 2 * (hadamard (row x i) 1 + hadamard (row x i) 2 + hadamard (row x i) 3)
      ≤ 3 * (p-b) ∧ hadamard (row x i) 0 -
      (hadamard (row x i) 1 + hadamard (row x i) 2 + hadamard (row x i) 3) =
      min (2*b) (q+a+b-p)
  simp [hadamard]
  change 2*(|p+q-a-b|/2+|p+a-q-b|/2+|p+b-q-a|/2) ≤ 3*(p-b) ∧
    (p+q+a+b)/2-(|p+q-a-b|/2+|p+a-q-b|/2+|p+b-q-a|/2) = min (2*b) (q+a+b-p)
  rw [abs_of_nonneg (by linarith : 0 ≤ p+q-a-b),abs_of_nonneg (by linarith : 0 ≤ p+a-q-b)]
  rcases le_total 0 (p+b-q-a) with t|t
  · rw [abs_of_nonneg t,min_eq_right (by linarith : q+a+b-p ≤ 2*b)]
    constructor <;> linarith
  · rw [abs_of_nonpos t,min_eq_left (by linarith : 2*b ≤ q+a+b-p)]
    constructor <;> linarith

theorem height (h : Inside x) (e : OrderedRows x) (i : I) :
    0 < excess (transform x) i := by
  rw [(row_bounds e i).2,lt_min_iff]
  exact ⟨mul_pos (by norm_num) (positive h _),sub_pos.mpr (strict_four h i)⟩

end Cap

end
end EPI.Quartet.Asymptotic
