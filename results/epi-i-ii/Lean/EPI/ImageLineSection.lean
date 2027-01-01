import EPI.ImageAllPairs

/-! Exact scheme-theoretic intersection polynomial with the marked line. There is a double factor and four pairwise distinct simple factors. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

def residual (x : Point K) : H 2 K := ∏ i, vanishAt (boundary x i)

theorem residual_four (x : Point K) : Four x (residual x) 4 := by
  constructor
  · simpa [residual] using IsHomogeneous.prod univ (fun i => vanishAt (boundary x i))
      (fun _ => 1) (fun _ _ => linear_vanish _)
  intro i
  rw [residual,map_prod]
  exact prod_eq_zero (mem_univ i) (vanish_self _)

theorem residual_base (o : Marked.Open x) : eval ![1,0] (residual x) ≠ 0 := by
  simp only [residual,map_prod,vanishing]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp [wedge]
  exact o.line i

theorem residual_simple (o : Marked.Open x) (i : Fin 4) :
    diff (boundary x i) (residual x) ![1,0] ≠ 0 := by
  rw [residual,← mul_prod_erase _ _ (mem_univ i),diff_mul,vanish_self,zero_mul,zero_add,
    diff_vanish,map_prod]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun j h => ?_) ?_
  · rw [vanishing]
    exact (boundary_sep o).distinct i j (mem_erase.mp h).1.symm
  simp [wedge]
  exact o.line i

variable [CharZero K]

theorem Equation.restriction (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) :
    ∃ c : K, c ≠ 0 ∧ trace F = X 1^2 * (C c * residual x) := by
  obtain ⟨r,v,e⟩ := trace_factor (d:=4) o s a.vanishes a.degree
  have t : r ≠ 0 := fun z => a.trace_ne o s (by rw [e,z,mul_zero])
  let c := eval ![1,0] r / eval ![1,0] (residual x)
  have f : Four x (r - C c * residual x) 4 :=
    ⟨v.hom.sub ((residual_four x).hom.C_mul c),
      fun i => by rw [map_sub,map_mul,v.vanish,(residual_four x).vanish,mul_zero,sub_zero]⟩
  have g : r - C c * residual x = 0 := by
    by_contra h
    apply f.leading o h
    rw [map_sub,map_mul,eval_C,div_mul_cancel₀ _ (residual_base o),sub_self]
  exact ⟨c,div_ne_zero (v.leading o t) (residual_base o),
    by rw [e,sub_eq_zero.mp g]⟩

end
end EPI.Incidence.Image
