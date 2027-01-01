import EPI.ImageOrdinary

/-! The source of the sextic parametrization is one-to-one outside the twenty parameters. Each marked fiber is exactly its two prescribed branches. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

theorem Parallel.trans {d : ℕ} {p q r : Fin d → K}
    (h : Parallel p q) (e : q ≠ 0) (k : Parallel q r) : Parallel p r := by
  obtain ⟨c,rfl⟩ := h.scale e
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,k i j]

theorem parallel_pair {a b : Fin 2 → K} : Parallel a b ↔ wedge a b = 0 := by
  rw [wedge,sub_eq_zero]
  refine ⟨fun h => h 0 1,fun e i j => ?_⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exact e | exact e.symm

theorem parallel_param {a b : Fin 2 → K} (x : Point K) (h : Parallel a b) (l : b ≠ 0) :
    Parallel (atPair x a) (atPair x b) := by
  obtain ⟨c,rfl⟩ := h.scale l
  exact Parallel.of_scale (atRing_smul x b c)

theorem parameter_mark (o : Marked.Open x) (s : value Marked.system x = 0) (i : Branch) :
    Parallel (atPair x (branch x i)) (mark x i.1) := by
  rcases i with ⟨n,b⟩
  cases b
  · exact fun _ _ => mul_comm _ _
  exact (Parallel.of_scale (paired o s n)).symm

variable [CharZero K]

theorem mark_injective (o : Marked.Open x) (s : value Marked.system x = 0)
    {m n : Node} (e : Parallel (mark x m) (mark x n)) : m = n := by
  by_contra l
  obtain ⟨h,a,b,d⟩ := pair_linear o m 1 1
  obtain ⟨_,_,c,u,v,t⟩ := lift_nonzero o s m a (by rintro (_|_);exact b;exact d)
  obtain ⟨w,g⟩ := e.scale (mark_ne o s n)
  apply t
  rw [g,u.eval_smul,mark,← pull_at,v,map_mul,map_mul,remainder_other x (Ne.symm l)]
  ring

theorem unique_away (o : Marked.Open x) (s : value Marked.system x = 0)
    {a b : Fin 2 → K} (e : eval a (conductor x) ≠ 0) (n : b ≠ 0)
    (t : Parallel (atPair x a) (atPair x b)) : Parallel a b := by
  obtain ⟨r,q,h,l⟩ := inverse_at o s e
  obtain ⟨c,g⟩ := t.scale (atPair_ne o s n)
  have f (i : Fin 2) : eval a r * a i = c^4 * (eval b r * b i) := by
    change (eval a r • a) i = c^4 * (eval b r • b) i
    rw [← h.recovers,← h.recovers,g]
    exact (h.type i).eval_smul _ _
  intro i j
  apply mul_left_cancel₀ l
  rw [← mul_assoc,f,← mul_assoc (eval a r),f]
  ring

theorem mark_fiber (o : Marked.Open x) (s : value Marked.system x = 0)
    {a : Fin 2 → K} (e : a ≠ 0) (n : Node) :
    Parallel (atPair x a) (mark x n) ↔ ∃ b, Parallel a (branch x (n,b)) := by
  constructor
  · intro h
    by_cases u : eval a (conductor x) ≠ 0
    · exact ⟨false,unique_away o s u (branch_nonzero o _) h⟩
    rw [conductor_outside] at u
    push Not at u
    obtain ⟨⟨m,b⟩,v⟩ := u
    have t := parallel_pair.mpr v
    have r := parallel_param x t (branch_nonzero o _)
    have z : Parallel (atPair x a) (mark x m) :=
      r.trans (atPair_ne o s (branch_nonzero o _)) (parameter_mark o s (m,b))
    obtain rfl := mark_injective o s (z.symm.trans (atPair_ne o s e) h)
    exact ⟨b,t⟩
  rintro ⟨b,v⟩
  exact (parallel_param x v (branch_nonzero o _)).trans
    (atPair_ne o s (branch_nonzero o _)) (parameter_mark o s (n,b))

end
end EPI.Incidence.Image
