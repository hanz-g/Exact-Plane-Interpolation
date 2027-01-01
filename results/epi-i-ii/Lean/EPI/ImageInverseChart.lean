import EPI.ImageShadow

/-! A pair of inverse forms through any point away from the marks. Multiplication by one separating form makes every degree-six binary form descend. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] [CharZero K] {x : Point K} {F f : H 3 K} {P : Fin 3 → K}

structure Away (x : Point K) (P : Fin 3 → K) (f : H 3 K) : Prop where
  hom : f.IsHomogeneous 20
  unit : eval P f ≠ 0
  vanish : ∀ i, eval (branch x i) (pull x f) = 0

theorem Away.extend (v : Away x P f) (o : Marked.Open x) (s : value Marked.system x = 0)
    {h : H 2 K} (a : h.IsHomogeneous 6) :
    ∃ q : H 3 K, q.IsHomogeneous 21 ∧ pull x q = pull x f * h := by
  have u := (pull_hom x v.hom).mul a
  apply (extends_iff (d:=21) o s (by decide) u).mpr
  intro i
  rw [map_mul,map_mul (_root_.MvPolynomial.eval (branch x (i,true))),
    v.vanish,v.vanish,zero_mul,zero_mul,mul_zero]

theorem Away.pair (v : Away x P f) (o : Marked.Open x) (s : value Marked.system x = 0)
    {h : H 2 K} (a : h.IsHomogeneous 5) :
    ∃ q : Fin 2 → H 3 K, (∀ i, (q i).IsHomogeneous 21) ∧
      ∀ i, pull x (q i) = (pull x f*h)*X i := by
  choose q b e using fun i => v.extend o s (a.mul (isHomogeneous_X K i))
  exact ⟨q,b,fun i => by rw [e,mul_assoc]⟩

def InverseChart (x : Point K) (P : Fin 3 → K) (q : Fin 2 → H 3 K) :=
  (∀ i, (q i).IsHomogeneous 21) ∧ (fun i => eval P (q i)) ≠ 0 ∧
    ∃ r : H 2 K, ∀ i, pull x (q i) = r*X i

theorem Equation.zero (a : Equation x F) (o : Marked.Open x) (s : value Marked.system x = 0)
    (e : eval P F = 0) {z : H 3 K} (t : pull x z = 0) : eval P z = 0 := by
  obtain ⟨u,rfl⟩ := (a.criterion o s z).mp t
  rw [map_mul,e,zero_mul]

theorem split_origin_binary {h : H 2 K} (m : h.IsHomogeneous 6) :
    ∃ b c : H 2 K, b.IsHomogeneous 5 ∧ c.IsHomogeneous 5 ∧ h = b*X 0+c*X 1 := by
  let r : H 2 K := C (eval ![1,0] h) * X 0 ^ 5
  have u : (r : H 2 K).IsHomogeneous 5 := isHomogeneous_C_mul_X_pow _ _ _
  have j := m.sub (u.mul (isHomogeneous_X K 0))
  obtain ⟨b,d,e⟩ := binary_div (d:=5) j (by simp [r])
  exact ⟨r,b,u,d,by rw [sub_eq_iff_eq_add.mp e,add_comm,mul_comm (X 1)]⟩

theorem chart (a : Equation x F) (o : Marked.Open x) (s : value Marked.system x = 0)
    (e : eval P F = 0) (w : ¬ OnMark x P) :
    ∃ q, InverseChart x P q := by
  obtain ⟨f,d,t,l⟩ := away o s w
  have v : Away x P f := ⟨d,t,l⟩
  by_contra n
  have zero (h : H 2 K) (m : h.IsHomogeneous 6) (p : H 3 K)
      (k : pull x p = pull x f*h) : eval P p = 0 := by
    obtain ⟨b,c,u,r,z⟩ := split_origin_binary m
    obtain ⟨q0,g0,j0⟩ := v.pair o s u
    obtain ⟨q1,g1,j1⟩ := v.pair o s r
    have h0 : (fun i => eval P (q0 i)) = 0 :=
      Classical.byContradiction fun e => n ⟨q0,g0,e,_,j0⟩
    have h1 : (fun i => eval P (q1 i)) = 0 :=
      Classical.byContradiction fun e => n ⟨q1,g1,e,_,j1⟩
    have t' : pull x (p-(q0 0+q1 1)) = 0 := by
      rw [map_sub,map_add,k,j0,j1,z]
      ring
    have b' := a.zero o s e t'
    rw [map_sub,map_add,show eval P (q0 0) = 0 from congrFun h0 0,
      show eval P (q1 1) = 0 from congrFun h1 1,zero_add,sub_zero] at b'
    exact b'
  apply w
  refine ⟨none,?_⟩
  have vanish (i : Fin 3) : P i = 0 := by
    have y := zero (V x i) (V_degree x i) (f*X i) (by rw [map_mul,pull_X])
    rw [map_mul,eval_X] at y
    exact (mul_eq_zero.mp y).resolve_left t
  intro i j
  rw [vanish,vanish j,zero_mul,zero_mul]

end
end EPI.Incidence.Image
