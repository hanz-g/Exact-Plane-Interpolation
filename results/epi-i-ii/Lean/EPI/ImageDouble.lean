import EPI.ImageParam

/-! Two different tangent directions at the distinguished node force two factors on the section by the line. The proof divides the two parametrized coordinates by st. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {p a b : H 3 K} {d : ℕ}

theorem at_origin (h : pull x p = 0) : eval ![1,0,0] p = 0 := by
  rw [← (Marked.endpoints x).2,← pull_eval,h,map_zero]

theorem divide_common (v : p = X 1*a+X 2*b) (h : pull x p = 0) :
    U x*pull x a + W x*pull x b = 0 := by
  rw [v,map_add,map_mul,map_mul,pull_X,pull_X,factor_y,factor_z,
    mul_assoc _ (U x),mul_assoc _ (W x),← mul_add] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

theorem both (o : Marked.Open x) (v : p = X 1*a+X 2*b)
    (u : b.IsHomogeneous d) (w : a.IsHomogeneous d) (h : pull x p = 0) :
    eval ![1,0,0] a = 0 ∧ eval ![1,0,0] b = 0 := by
  have s := divide_common v h
  have l := congrArg (eval ![(1:K),0]) s
  have r := congrArg (eval ![(0:K),1]) s
  rw [map_add,map_mul,map_mul,pull_eval,pull_eval,(Marked.endpoints x).2] at l
  have e : eval ![1,0,0] a = 0 := by
    have z : x 4 ≠ 0 := o.top
    simpa [U,W,z] using l
  have t : (![x 0,0,0] : Fin 3 → K) = x 0 • ![1,0,0] := by
    funext i
    fin_cases i <;> simp
  rw [map_add,map_mul,map_mul,pull_eval,pull_eval,(Marked.endpoints x).1,t,
    w.eval_smul,u.eval_smul,e] at r
  have z : x 0 ≠ 0 := o.base
  exact ⟨e,by simpa [U,W,z] using r⟩

variable [Infinite K]

theorem double (o : Marked.Open x) (h : pull x p = 0) (q : p.IsHomogeneous (d+2)) :
    ∃ g f : H 3 K, g.IsHomogeneous (d+1) ∧ f.IsHomogeneous d ∧ p = X 1*g + X 2^2*f := by
  obtain ⟨a,b,u,v,w⟩ := split_origin q (at_origin h)
  obtain ⟨s,t,y,z,k⟩ := split_origin v (both o w v u h).2
  have r := (isHomogeneous_X K (2:Fin 3)).mul y
  rw [Nat.add_comm] at r
  refine ⟨a+X 2*s,t,u.add r,z,?_⟩
  rw [w,k]
  ring

theorem linear (o : Marked.Open x) (h : pull x p = 0) (q : p.IsHomogeneous 1) :
    p = 0 := by
  obtain ⟨a,b,u,v,w⟩ := split_origin (d:=0) q (at_origin h)
  obtain ⟨y,z⟩ := both o w v u h
  rw [w,constant_zero u y,constant_zero v z,mul_zero,mul_zero,add_zero]

end
end EPI.Incidence.Image
