import EPI.LeadingLayer
import EPI.IncidenceResult

/-! Restriction of a homogeneous ternary form to the marked line, and exact division by a coordinate. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

abbrev H (n : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin n) K
abbrev forms (K : Type*) [Field K] (n d : ℕ) := homogeneousSubmodule (Fin n) K d

variable {K : Type*} [Field K] {m n d : ℕ}

theorem subst_eval (f : Fin m → H n K) (p : H m K) (u : Fin n → K) :
    eval u (aeval f p) = eval (fun i => eval u (f i)) p := by
  have v : (aeval (R:=K) u).comp (aeval f) = aeval fun i => eval u (f i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,aeval_eq_eval]
  exact DFunLike.congr_fun v p

theorem kernel_coordinate (p : H n K) (f : Fin n → H n K) (i : Fin n)
    (a : f i = 0) (b : ∀ j, j ≠ i → f j = X j) (z : aeval f p = 0) :
    (X i : H n K) ∣ p := by
  let I := Ideal.span ({X i} : Set (H n K))
  let q := Ideal.Quotient.mkₐ K I
  have e : q.comp (aeval f) = q := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,aeval_X]
    by_cases h : j=i
    · subst j
      rw [a,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    rw [b j h]
  have r := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply,z,map_zero] at r
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp r.symm)

theorem divide {p q : H n K} (i : Fin n) (h : p.IsHomogeneous (d+1))
    (e : p = X i * q) : q.IsHomogeneous d := by
  intro a k
  have u : p.coeff (Finsupp.single i 1 + a) ≠ 0 := by
    rw [e,coeff_X_mul]
    exact k
  have r := h u
  simp only [map_add,Finsupp.weight_single,Pi.one_apply,one_smul] at r
  omega

def trace : H 3 K →ₐ[K] H 2 K := aeval ![X 0,0,X 1]
def extend : H 2 K →ₐ[K] H 3 K := aeval ![X 0,X 2]

theorem trace_extend (p : H 2 K) : trace (extend p) = p := by
  have u : (trace (K:=K)).comp extend = AlgHom.id K (H 2 K) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j <;> simp [trace,extend,AlgHom.comp_apply]
  exact DFunLike.congr_fun u p

theorem trace_eval (p : H 3 K) (u v : K) :
    eval ![u,v] (trace p) = eval ![u,0,v] p := by
  rw [trace,subst_eval]
  congr 2
  funext i
  fin_cases i <;> simp

theorem trace_zero (p : H 3 K) : trace p = 0 ↔ X 1 ∣ p := by
  constructor
  · intro h
    let f : Fin 3 → H 3 K := ![X 0,0,X 2]
    have u : (extend (K:=K)).comp trace = aeval f := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j <;> simp [trace,extend,AlgHom.comp_apply,f]
    apply kernel_coordinate p f 1 rfl
    · intro j e
      fin_cases j <;> first | rfl | exact (e rfl).elim
    rw [← u,AlgHom.comp_apply,h,map_zero]
  rintro ⟨q,rfl⟩
  simp [trace]

theorem trace_hom {p : H 3 K} (h : p.IsHomogeneous d) : (trace p).IsHomogeneous d := by
  have r : ∀ i : Fin 3, (![X 0,0,X 1] i : H 2 K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact isHomogeneous_X K 0
    · exact isHomogeneous_zero (Fin 2) K 1
    exact isHomogeneous_X K 1
  simpa only [one_mul,extend,trace] using h.aeval _ r

theorem extend_hom {p : H 2 K} (h : p.IsHomogeneous d) : (extend p).IsHomogeneous d := by
  have r : ∀ i : Fin 2, (![X 0,X 2] i : H 3 K).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact isHomogeneous_X K 0
    exact isHomogeneous_X K 2
  simpa only [one_mul,extend,trace] using h.aeval _ r

end
end EPI.Incidence.Image
