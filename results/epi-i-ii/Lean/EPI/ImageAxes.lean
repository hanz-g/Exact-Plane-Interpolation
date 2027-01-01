import EPI.ImageRestriction

/-! Division twice at the distinguished point. Only evaluation and the coordinate ideal are needed. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {p : H 3 K} {q : H 2 K} {d : ℕ}

theorem constant {n : ℕ} {u : H n K} (h : u.IsHomogeneous 0) :
    u = C (u.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h.totalDegree_le)

theorem constant_zero {n : ℕ} {u : H n K} (h : u.IsHomogeneous 0)
    {z : Fin n → K} (v : eval z u = 0) : u = 0 := by
  rw [constant h,eval_C] at v
  rw [constant h,v,map_zero]

theorem split_y (h : p.IsHomogeneous (d+1)) :
    ∃ a, IsHomogeneous a d ∧ p = X 1*a + extend (trace p) := by
  have z := (trace_zero (p-extend (trace p))).mp
    (by rw [map_sub,trace_extend,sub_self])
  obtain ⟨a,v⟩ := z
  exact ⟨a,divide 1 (h.sub (extend_hom (trace_hom h))) v,sub_eq_iff_eq_add.mp v⟩

theorem binary_div [Infinite K] (h : q.IsHomogeneous (d+1))
    (v : eval ![1,0] q = 0) :
    ∃ b : H 2 K, IsHomogeneous b d ∧ q = X 1*b := by
  let f : Fin 2 → H 2 K := ![X 0,0]
  have z : aeval f q = 0 := by
    have l : ∀ i, IsHomogeneous (f i) 1 := by
      intro i
      fin_cases i
      · exact isHomogeneous_X K 0
      exact isHomogeneous_zero _ K 1
    apply (h.aeval f l).eq_zero_of_forall_eval_eq_zero
    intro u
    rw [subst_eval]
    have e : (fun i => eval u (f i)) = u 0 • ![1,0] := by
      funext i
      fin_cases i <;> simp [f]
    rw [e,h.eval_smul,v,mul_zero]
  obtain ⟨b,e⟩ := kernel_coordinate q f 1 rfl (by
    intro j a
    fin_cases j
    · rfl
    exact (a rfl).elim) z
  exact ⟨b,divide 1 h e,e⟩

theorem split_origin [Infinite K] (h : p.IsHomogeneous (d+1))
    (v : eval ![1,0,0] p = 0) :
    ∃ a b : H 3 K, IsHomogeneous a d ∧ IsHomogeneous b d ∧ p = X 1*a + X 2*b := by
  obtain ⟨a,ha,e⟩ := split_y h
  obtain ⟨b,hb,t⟩ := binary_div (trace_hom h) ((trace_eval p 1 0).trans v)
  refine ⟨a,extend b,ha,extend_hom hb,?_⟩
  conv_lhs => rw [e,t,map_mul]
  simp [extend]

end
end EPI.Incidence.Image
