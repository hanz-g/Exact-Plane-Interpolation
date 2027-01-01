import EPI.ImageSimple

/-! Delete the two factors belonging to a node and interpolate the remaining values by a linear form. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

def rest (n : Node) : Finset Branch := (univ.erase (n,false)).erase (n,true)

def remainder (x : Point K) (n : Node) : H 2 K :=
  ∏ i ∈ rest n, vanishAt (branch x i)

theorem rest_iff (i : Branch) (n : Node) : i ∈ rest n ↔ i.1 ≠ n := by
  rcases i with ⟨m,b⟩
  cases b <;> simp [rest]

theorem remainder_hom (x : Point K) (n : Node) :
    (remainder x n).IsHomogeneous 18 := by
  have r : (rest n).card = 18 := by
    rw [rest,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ]
    decide
  simpa [remainder,r] using IsHomogeneous.prod (rest n)
    (fun i => vanishAt (branch x i)) (fun _ => 1) (fun _ _ => linear_vanish _)

theorem remainder_identity (x : Point K) (n : Node) :
    conductor x = vanishAt (branch x (n,false))*vanishAt (branch x (n,true))*remainder x n := by
  rw [conductor,← mul_prod_erase _ _ (mem_univ (n,false)),
    ← mul_prod_erase _ _ (show (n,true) ∈ univ.erase (n,false) by simp),mul_assoc]
  rfl

theorem remainder_other (x : Point K) {m n : Node} (e : m ≠ n) (b : Bool) :
    eval (branch x (m,b)) (remainder x n) = 0 := by
  rw [remainder,map_prod]
  exact prod_eq_zero ((rest_iff (m,b) n).mpr e) (vanish_self _)

theorem remainder_at (o : Marked.Open x) (n : Node) (b : Bool) :
    eval (branch x (n,b)) (remainder x n) ≠ 0 := by
  rw [remainder,map_prod]
  apply prod_ne_zero_iff.mpr
  intro j h
  rw [vanishing]
  exact (branch_sep o).distinct _ _ (fun e => (rest_iff j n).mp h (congrArg Prod.fst e.symm))

theorem pair_linear (o : Marked.Open x) (n : Node) (a b : K) :
    ∃ l : H 2 K, l.IsHomogeneous 1 ∧ eval (branch x (n,false)) l = a ∧
      eval (branch x (n,true)) l = b := by
  let s := branch x (n,false)
  let t := branch x (n,true)
  have e : wedge s t ≠ 0 := (branch_sep o).distinct _ _ (by simp)
  have f : wedge t s ≠ 0 := (branch_sep o).distinct _ _ (by simp)
  refine ⟨C (a/wedge s t)*vanishAt t+C (b/wedge t s)*vanishAt s,
    ((linear_vanish _).C_mul _).add ((linear_vanish _).C_mul _),?_,?_⟩
  · change eval s _ = a
    rw [map_add,map_mul,map_mul,eval_C,vanish_self,mul_zero,add_zero,vanishing,div_mul_cancel₀ _ e]
  change eval t _ = b
  rw [map_add,map_mul,map_mul,eval_C,eval_C,vanish_self,mul_zero,zero_add,vanishing,div_mul_cancel₀ _ f]

end
end EPI.Incidence.Image
