import EPI.ImageBranchJet

/-! Five quartics with a multiplicative identity cutting out the split quadratic term of the sextic. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

structure SplitRelation (F : H 3 K) (P U V : Fin 3 → K) (f g c k l t : H 3 K) : Prop where
  identity : f*g*c-k*k*l = F*t
  unit : eval P c ≠ 0
  vanF : eval P f = 0
  vanG : eval P g = 0
  vanK : eval P k = 0
  vanL : eval P l = 0
  fU : diff P f U = 0
  fV : diff P f V ≠ 0
  gU : diff P g U ≠ 0
  gV : diff P g V = 0

variable [CharZero K]

theorem Equation.quartics (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (n : Node) :
    ∃ f g c k l t, SplitRelation F (mark x n) (velocity x (n,false))
      (velocity x (n,true)) f g c k l t ∧
      f.IsHomogeneous 4 ∧ g.IsHomogeneous 4 ∧ c.IsHomogeneous 4 ∧
      k.IsHomogeneous 4 ∧ l.IsHomogeneous 4 := by
  obtain ⟨h,ah,b,d⟩ := pair_linear o n 1 1
  have z (j : Bool) : eval (branch x (n,j)) h = 1 := by cases j;exact b;exact d
  obtain ⟨L,hL,c,hc,pc,vc⟩ := lift_nonzero o s n ah z
  obtain ⟨f,hf,pf,vf,jf⟩ := lift_branch o s n
    ((linear_vanish (branch x (n,false))).mul (ah.pow 3))
  obtain ⟨g,hg,pg,vg,jg⟩ := lift_branch o s n
    ((linear_vanish (branch x (n,true))).mul (ah.pow 3))
  obtain ⟨k,hk,pk,vk,_⟩ := lift_branch o s n (ah.pow 4)
  obtain ⟨l,hl,pl,vl,_⟩ := lift_branch o s n (hL.mul (ah.pow 3))
  have e : pull x (f*g*c-k*k*l) = 0 := by
    simp only [map_sub,map_mul,pf,pg,pc,pk,pl,remainder_identity x n]
    ring
  obtain ⟨t,w⟩ := (a.criterion o s _).mp e
  refine ⟨f,g,c,k,l,t,⟨w,vc,vf,vg,vk,vl,?_,?_,?_,?_⟩,hf,hg,hc,hk,hl⟩
  · rw [jf,map_mul,vanish_self,zero_mul]
  · rw [Ne,jf,map_mul,map_pow,z,one_pow,mul_one,vanishing]
    exact (branch_sep o).distinct _ _ (by simp)
  · rw [Ne,jg,map_mul,map_pow,z,one_pow,mul_one,vanishing]
    exact (branch_sep o).distinct _ _ (by simp)
  rw [jg,map_mul,vanish_self,zero_mul]

end
end EPI.Incidence.Image
