import EPI.ImageInverse

/-! Four fixed points on the marked line. In the critical degree four the value at the first node determines the remaining coefficient. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {p q : H 2 K} {d : ℕ}

structure Four (x : Point K) (p : H 2 K) (d : ℕ) : Prop where
  hom : p.IsHomogeneous d
  vanish : ∀ i, eval (boundary x i) p = 0

theorem Four.small (a : Four x p d) (o : Marked.Open x) (l : d ≤ 3) : p = 0 := by
  have v : ∀ i, eval (boundary x i) (trace (extend p)) = 0 := by
    rw [trace_extend]
    exact a.vanish
  have t := (trace_zero _).mpr (four o (extend_hom a.hom) l v)
  rwa [trace_extend] at t

theorem Four.div_z [Infinite K] (a : Four x p (d+1)) (o : Marked.Open x)
    (e : eval ![1,0] p = 0) : ∃ r : H 2 K, Four x r d ∧ p = X 1*r := by
  obtain ⟨r,u,h⟩ := binary_div a.hom e
  refine ⟨r,⟨u,fun i => ?_⟩,h⟩
  have v := a.vanish i
  rw [h,map_mul,eval_X] at v
  exact (mul_eq_zero.mp v).resolve_left (o.line i)

theorem Four.leading [Infinite K] (a : Four x p 4) (o : Marked.Open x) (n : p ≠ 0) :
    eval ![1,0] p ≠ 0 := by
  intro v
  obtain ⟨r,u,h⟩ := a.div_z (d:=3) o v
  exact n (by rw [h,u.small o le_rfl,mul_zero])

theorem Four.sub_top [Infinite K] (a : Four x p 4) (o : Marked.Open x) (n : p ≠ 0)
    (b : Four x q (4+d)) :
    ∃ r : H 2 K, r.IsHomogeneous d ∧ Four x (q-p*r) (4+d) ∧
      eval ![1,0] (q-p*r) = 0 := by
  let u := eval ![1,0] q / eval ![1,0] p
  let r := C u * (X 0 : H 2 K)^d
  have h : r.IsHomogeneous d := isHomogeneous_C_mul_X_pow _ _ _
  refine ⟨r,h,⟨b.hom.sub (a.hom.mul h),fun i => ?_⟩,?_⟩
  · rw [map_sub,map_mul,b.vanish,a.vanish,zero_mul,sub_zero]
  simp [r,u,mul_div_cancel₀ _ (a.leading o n)]

theorem Four.factor [Infinite K] (a : Four x p 4) (o : Marked.Open x) (n : p ≠ 0)
    (b : Four x q (4+d)) :
    ∃ r : H 2 K, r.IsHomogeneous d ∧ q = p*r := by
  induction d generalizing q with
  | zero =>
    obtain ⟨u,h,e,t⟩ := a.sub_top o n b
    obtain ⟨r,y,z⟩ := e.div_z (d:=3) o t
    exact ⟨u,h,sub_eq_zero.mp (by rw [z,y.small o le_rfl,mul_zero])⟩
  | succ d ih =>
    obtain ⟨u,h,e,t⟩ := a.sub_top o n b
    obtain ⟨r,y,z⟩ := e.div_z (d:=4+d) o t
    obtain ⟨v,j,k⟩ := ih y
    refine ⟨u+v*X 1,h.add (j.mul (isHomogeneous_X K _)),?_⟩
    rw [sub_eq_iff_eq_add.mp z,k]
    ring

end
end EPI.Incidence.Image
