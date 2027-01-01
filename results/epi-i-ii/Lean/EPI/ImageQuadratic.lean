import EPI.ImagePolar

/-! Recover the nonzero mixed term by polarizing the quartic identity. Both coefficients multiplying the quadratic terms are units at the node. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

variable {U V : Fin 3 → K} {f g c k l t : H 3 K}

theorem SplitRelation.polarized (r : SplitRelation F P U V f g c k l t)
    (h : eval P F = 0) (j : diff P F = 0) (u v : Fin 3 → K) :
    eval P t * polar P u v F =
      eval P c * (diff P f u * diff P g v + diff P f v * diff P g u) := by
  have e := congrArg (polar P u v) r.identity
  simp only [polar_sub,polar_mul,diff_mul,map_mul,r.vanF,r.vanG,r.vanK,r.vanL,h,j,
    LinearMap.zero_apply,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at e
  exact e.symm

theorem SplitRelation.at_mixed (r : SplitRelation F P U V f g c k l t)
    (h : eval P F = 0) (j : diff P F = 0) :
    eval P t ≠ 0 ∧ polar P U V F ≠ 0 := by
  have a := r.polarized h j U V
  rw [r.fU,zero_mul,zero_add] at a
  exact mul_ne_zero_iff.mp (a.symm ▸ mul_ne_zero r.unit (mul_ne_zero r.fV r.gU))

theorem SplitRelation.split (r : SplitRelation F P U V f g c k l t)
    (h : eval P F = 0) (j : diff P F = 0) :
    ∃ b : K, b ≠ 0 ∧ ∀ u v, polar P u v F =
      b * (diff P f u * diff P g v + diff P f v * diff P g u) := by
  have d := (r.at_mixed h j).1
  refine ⟨eval P c / eval P t,div_ne_zero r.unit d,fun u v => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff d,mul_comm,r.polarized h j]

theorem SplitRelation.independent (r : SplitRelation F P U V f g c k l t) :
    Function.Surjective ((diff P f).prod (diff P g)) := by
  rintro ⟨x,y⟩
  refine ⟨(x / diff P f V) • V + (y / diff P g U) • U,?_⟩
  ext <;> simp [r.fU,r.gV,div_mul_cancel₀ _ r.fV,div_mul_cancel₀ _ r.gU]

end
end EPI.Incidence.Image
