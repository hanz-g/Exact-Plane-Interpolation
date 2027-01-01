import EPI.QuartetCollision

/-! Degree by degree row reduction to the exact graded target. This removes redundant ambient quotient rows from normalizedSeries. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

abbrev Row (J : ∀ j, Layer K j →ₗ[K] Z) (j : ℕ) := Layer K j ⧸ symbolKernel J j
abbrev Rows (J : ∀ j, Layer K j →ₗ[K] Z) (k : ℕ) := ∀ i : Fin k, Row J i.val

structure Split (J : ∀ j, Layer K j →ₗ[K] Z) where
  row : ∀ j, Z →ₗ[K] Row J j
  earlier : ∀ j z, z ∈ previous J j → row j z = 0
  pivot : ∀ j u, row j (J j u) = (symbolKernel J j).mkQ u

theorem exists_row (J : ∀ j, Layer K j →ₗ[K] Z) (j : ℕ) :
    ∃ r : Z →ₗ[K] Row J j, (∀ z ∈ previous J j, r z = 0) ∧
      ∀ u, r (J j u) = (symbolKernel J j).mkQ u := by
  let A := (previous J j).mkQ.comp (J j)
  let B := range A
  obtain ⟨r,h⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  refine ⟨A.quotKerEquivRange.symm.toLinearMap.comp (r.comp (previous J j).mkQ),?_,?_⟩
  · intro z hz
    change A.quotKerEquivRange.symm (r ((previous J j).mkQ z)) = 0
    have h0 : (previous J j).mkQ z = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hz
    rw [h0,map_zero,map_zero]
  · intro u
    change A.quotKerEquivRange.symm (r (A u)) = (ker A).mkQ u
    let v := A.quotKerEquivRange ((ker A).mkQ u)
    have hv : B.subtype v = A u := A.quotKerEquivRange_apply_mk u
    have hr : r (A u) = v := by
      rw [← hv]
      exact LinearMap.congr_fun h v
    rw [hr]
    exact A.quotKerEquivRange.symm_apply_apply _

def split (J : ∀ j, Layer K j →ₗ[K] Z) : Split J where
  row j := (exists_row J j).choose
  earlier j := (exists_row J j).choose_spec.1
  pivot j := (exists_row J j).choose_spec.2

theorem row_rank (J : ∀ j, Layer K j →ₗ[K] Z) (j : ℕ) :
    finrank K (Row J j) = innerSize J j := Submodule.finrank_quotient _

theorem rows_rank [FiniteDimensional K Z] (J : ∀ j, Layer K j →ₗ[K] Z) (k : ℕ) :
    finrank K (Rows J k) = finrank K (previous J k) := by
  unfold Rows
  rw [finrank_pi_fintype,← inner_sum,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => row_rank J i.val)

theorem Split.agree (s t : Split J) {z : Z} (h : z ∈ previous J (j+1)) :
    s.row j z = t.row j z := by
  rw [previous] at h
  obtain ⟨x,hx,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add,map_add,s.earlier j x hx,t.earlier j x hx,s.pivot,t.pivot]

end
end EPI.Collision
