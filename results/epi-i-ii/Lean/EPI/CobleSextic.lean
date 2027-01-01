import EPI.CobleAffine

/-! At an affine point the two vanishing partials imply vanishing of the third by Euler. The dehomogenized sextic is a section with the prescribed double zeros. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image
variable {F : H 3 K} {x : Point K}

theorem proj_two (h : F.IsHomogeneous n) :
    affine F ∈ markedIdeal p ^ 2 ↔
      eval (planePoint p) F = 0 ∧ ∀ i, eval (planePoint p) (pderiv i F) = 0 := by
  rw [mem_two,affine_value]
  simp only [affine_partial]
  refine ⟨?_,fun k => ⟨k.1,fun _ => k.2 _⟩⟩
  rintro ⟨e,z⟩
  refine ⟨e,?_⟩
  intro i
  cases i using Fin.cases
  · have t := diff_euler h (planePoint p)
    rw [e,mul_zero] at t
    change (∑ i, planePoint p i * eval (planePoint p) (pderiv i F)) = 0 at t
    rw [Fin.sum_univ_succ] at t
    simpa only [z,mul_zero,sum_const_zero,add_zero,show planePoint p 0 = 1 from rfl,
      one_mul] using t
  exact z _

theorem mark_at (e : FieldOfDefinition →+* K) (i : Ten) :
    Parallel (planePoint (site (point e) i)) (mark (point e) (ordered i)) :=
  (Parallel.of_scale (Coble.homogeneous e i)).symm

theorem sextic_sections [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Equation (point e) F) : affine F ∈ sections (site (point e)) J := by
  rw [mem_sections]
  refine ⟨affine_degree a.degree,fun i => ?_⟩
  change affine F ∈ markedIdeal _ ^ 2
  rw [proj_two a.degree,a.singular_iff (opens e) (point_solves e)]
  exact ⟨_,mark_at e i⟩

def residualPoint (x : Point K) (i : Fin 4) := atPair x ![root x i,1]

theorem residual_chart (e : FieldOfDefinition →+* K) :
    residualPoint (point e) 0 0 ≠ 0 := by
  change onLine (point e) (Term.atPoint (point e) (anchor 0)) 0 ≠ 0
  rw [evaluate]
  exact persists e (u:=Marked.X (anchor 0)) (by decide +kernel)

theorem residual_away [CharZero K] (o : Marked.Open x)
    (s : value Marked.system x = 0) (i : Fin 4) : ¬OnMark x (residualPoint x i) := by
  rintro ⟨n,t⟩
  have e : ![root x i,1] ≠ 0 := fun u => one_ne_zero (congrFun u 1 : (1:K) = 0)
  obtain ⟨b,q⟩ := (mark_fiber o s e n).mp t
  have h := (parameter_sep o).distinct (original (.inr i)) (original (.inl (n,b)))
    (original_bijective.1.ne (by simp))
  rw [original_branch,original_residual] at h
  exact h (parallel_pair.mp q)

end
end EPI.Incidence.Coble
