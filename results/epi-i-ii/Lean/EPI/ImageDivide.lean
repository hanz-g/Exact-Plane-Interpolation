import EPI.ImageQuartic

/-! Every homogeneous relation is a multiple of the sextic. After matching the leading term on the line, divide by its equation and descend a degree. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] [CharZero K] {x : Point K} {p q : H 3 K} {d : ℕ}

theorem trace_factor (o : Marked.Open x) (s : value Marked.system x = 0)
    (h : pull x p = 0) (u : p.IsHomogeneous (d+2)) :
    ∃ r : H 2 K, Four x r d ∧ trace p = X 1^2*r := by
  obtain ⟨g,f,_,v,e⟩ := double o h u
  refine ⟨trace f,⟨trace_hom v,remaining o s h e⟩,?_⟩
  rw [e,map_add,map_mul,map_mul,map_pow,show trace (X 1 : H 3 K) = 0 by simp [trace],
    show trace (X 2 : H 3 K) = X 1 by simp [trace],zero_mul,zero_add]

theorem Equation.trace_ne (a : Equation x p) (o : Marked.Open x)
    (s : value Marked.system x = 0) : trace p ≠ 0 := by
  intro e
  obtain ⟨g,t⟩ := (trace_zero p).mp e
  have h := a.vanishes
  rw [t,map_mul] at h
  have v := noFive o s (divide (d:=5) 1 a.degree t) le_rfl
    ((mul_eq_zero.mp h).resolve_left (pull_y_ne _))
  exact a.nonzero (by rw [t,v,mul_zero])

theorem Equation.on_line (a : Equation x p) (o : Marked.Open x)
    (s : value Marked.system x = 0) (u : q.IsHomogeneous (6+d)) (h : pull x q = 0) :
    ∃ r : H 2 K, r.IsHomogeneous d ∧ trace q = trace p*r := by
  obtain ⟨g,v,e⟩ := trace_factor (d:=4) o s a.vanishes a.degree
  have t : g ≠ 0 := fun z => a.trace_ne o s (by rw [e,z,mul_zero])
  have r : q.IsHomogeneous (4+d+2) := by rwa [show 4+d+2 = 6+d by omega]
  obtain ⟨f,y,z⟩ := trace_factor o s h r
  obtain ⟨w,b,l⟩ := v.factor o t y
  exact ⟨w,b,by rw [e,z,l,mul_assoc]⟩

theorem Equation.reduce (a : Equation x p) (o : Marked.Open x)
    (s : value Marked.system x = 0) (u : q.IsHomogeneous (6+d)) (h : pull x q = 0) :
    ∃ r : H 2 K, ∃ g : H 3 K, r.IsHomogeneous d ∧
      q-p*extend r = X 1*g ∧ (q-p*extend r).IsHomogeneous (6+d) ∧ pull x g = 0 := by
  obtain ⟨r,z,e⟩ := a.on_line o s u h
  obtain ⟨g,t⟩ := (trace_zero (q-p*extend r)).mp
    (by rw [map_sub,map_mul,trace_extend,e,sub_self])
  have b := u.sub (a.degree.mul (extend_hom z))
  have c : pull x g = 0 := by
    have v := congrArg (pull x) t
    rw [map_sub,h,map_mul,a.vanishes,zero_mul,sub_zero,map_mul] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (pull_y_ne x)
  exact ⟨r,g,z,t,b,c⟩

theorem Equation.factor (a : Equation x p) (o : Marked.Open x)
    (s : value Marked.system x = 0) (u : q.IsHomogeneous (6+d)) (h : pull x q = 0) :
    ∃ r : H 3 K, r.IsHomogeneous d ∧ q = p*r := by
  induction d generalizing q with
  | zero =>
    obtain ⟨r,g,z,t,b,c⟩ := a.reduce o s u h
    have k := noFive o s (divide (d:=5) 1 b t) le_rfl c
    exact ⟨extend r,extend_hom z,sub_eq_zero.mp (by rw [t,k,mul_zero])⟩
  | succ d ih =>
    obtain ⟨r,g,z,t,b,c⟩ := a.reduce o s u h
    obtain ⟨w,j,rfl⟩ := ih (divide (d:=6+d) 1 b t) c
    refine ⟨w*X 1+extend r,(j.mul (isHomogeneous_X K _)).add (extend_hom z),?_⟩
    rw [sub_eq_iff_eq_add.mp t]
    ring

end
end EPI.Incidence.Image
