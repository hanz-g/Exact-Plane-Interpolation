import EPI.ImageDouble
import EPI.ImageInterpolation

/-! The four residual marks and the double point rule out every relation below degree six. No implicit equation or large minor is required. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {x : Point K} {p : H 3 K} {d : ℕ}

def boundary (x : Point K) (i : Fin 4) : Fin 2 → K :=
  ![Term.atPoint x (Marked.X (Marked.anchor i)),Term.atPoint x (Marked.Z (Marked.anchor i))]

theorem boundary_sep (o : Marked.Open x) : Separate (boundary x) where
  ne i := ⟨1,o.line i⟩
  distinct i j a := by
    have e : wedge (boundary x i) (boundary x j) =
        Term.atPoint x (Marked.lineWedge (Marked.anchor i) (Marked.anchor j)) := by
      rw [wedge,mul_comm ((boundary x i) 1)]
      rfl
    rw [e]
    exact o.residual i j a

theorem boundary_eval (s : value Marked.system x = 0) (i : Fin 4) (g : H 3 K) :
    eval ![Marked.root x i,1] (pull x g) = eval (boundary x i) (trace g) := by
  rw [pull_eval,boundary,trace_eval]
  change eval (Marked.onLine x (Term.atPoint x (Marked.anchor i))) _ = _
  rw [Marked.evaluate,show Term.atPoint x (Marked.Y (Marked.anchor i)) = 0 from
    Marked.line_eq s i]

theorem remaining (o : Marked.Open x) (s : value Marked.system x = 0)
    (h : pull x p = 0) {g f : H 3 K} (e : p = X 1*g + X 2^2*f) :
    ∀ i, eval (boundary x i) (trace f) = 0 := by
  intro i
  have a : eval (boundary x i) (trace p) = 0 := by
    rw [← boundary_eval s,h,map_zero]
  have t : trace (X 1 : H 3 K) = 0 := (trace_zero _).mpr (dvd_refl _)
  have z : trace (X 2 : H 3 K) = X 1 := by simp [trace]
  rw [e,map_add,map_mul,map_mul,t,zero_mul,zero_add,map_pow,z,map_mul,map_pow,eval_X] at a
  exact (mul_eq_zero.mp a).resolve_left (pow_ne_zero 2 (o.line i))

theorem four (o : Marked.Open x) {f : H 3 K} (u : f.IsHomogeneous d) (b : d ≤ 3)
    (h : ∀ i, eval (boundary x i) (trace f) = 0) : X 1 ∣ f := by
  have q := (trace_hom u).mul (isHomogeneous_X_pow 1 (3-d))
  rw [Nat.add_sub_of_le b] at q
  have t := (boundary_sep o).determine (by decide : 3+1 = Fintype.card (Fin 4)) q
    (fun i => by rw [map_mul,h,zero_mul])
  exact (trace_zero f).mp ((mul_eq_zero.mp t).resolve_right (pow_ne_zero _ (X_ne_zero _)))

variable [CharZero K]

theorem noFive (o : Marked.Open x) (s : value Marked.system x = 0)
    (u : p.IsHomogeneous d) (b : d ≤ 5) (h : pull x p = 0) : p = 0 := by
  induction d generalizing p with
  | zero => exact constant_zero u (at_origin h)
  | succ d ih =>
    cases d with
    | zero => exact linear o h u
    | succ d =>
      obtain ⟨g,f,_,v,e⟩ := double o h u
      obtain ⟨r,t⟩ := four o v (by omega) (remaining o s h e)
      have a : p = X 1*(g+X 2^2*r) := by rw [e,t]; ring
      rw [a,map_mul] at h
      have w := ih (divide 1 u a) (by omega) ((mul_eq_zero.mp h).resolve_left (pull_y_ne x))
      rw [a,w,mul_zero]

theorem least (o : Marked.Open x) (s : value Marked.system x = 0)
    (u : p.IsHomogeneous d) (h : pull x p = 0) (a : p ≠ 0) : 6 ≤ d :=
  Nat.le_of_not_gt fun t => a (noFive o s u (by omega) h)

end
end EPI.Incidence.Image
