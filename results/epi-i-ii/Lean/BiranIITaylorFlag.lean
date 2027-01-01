import BiranIIGraded
import BiranIIRestriction
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The two filtrations in §5. Each inner graded equation is tested in
    the quotient by all earlier rows; no splitting needs to be chosen. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

def previous (J : ∀ j, Layer K j →ₗ[K] Z) : ℕ → Submodule K Z
  | 0 => ⊥
  | j+1 => previous J j ⊔ range (J j)

def orderFlag (F : ∀ j, V →ₗ[K] Layer K j) : ℕ → Submodule K V
  | 0 => ⊤
  | j+1 => orderFlag F j ⊓ ker (F j)

def initialSpace (F : ∀ j, V →ₗ[K] Layer K j) (j : ℕ) : Submodule K (Layer K j) :=
  (orderFlag F j).map (F j)

def symbolKernel (J : ∀ j, Layer K j →ₗ[K] Z) (j : ℕ) : Submodule K (Layer K j) :=
  ker ((previous J j).mkQ.comp (J j))

def outerSize (F : ∀ j, V →ₗ[K] Layer K j) (j : ℕ) := finrank K (initialSpace F j)

def innerSize (J : ∀ j, Layer K j →ₗ[K] Z) (j : ℕ) := codim (symbolKernel J j)

theorem previous_le (J : ∀ j, Layer K j →ₗ[K] Z) {m j : ℕ} (hm : m < j) :
    range (J m) ≤ previous J j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [previous]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h|h
    · exact (ih h).trans le_sup_left
    · subst m; exact le_sup_right

theorem initial_step [FiniteDimensional K V] (F : ∀ j, V →ₗ[K] Layer K j) (j : ℕ) :
    outerSize F j + finrank K (orderFlag F (j+1)) = finrank K (orderFlag F j) := by
  rw [orderFlag]
  exact image_kernel (F j) (orderFlag F j)

theorem symbol_step [FiniteDimensional K Z] (J : ∀ j, Layer K j →ₗ[K] Z) (j : ℕ) :
    innerSize J j + finrank K (previous J j) = finrank K (previous J (j+1)) := by
  have h := ((previous J j).mkQ.comp (J j)).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp] at h
  have a := image_kernel (previous J j).mkQ (range (J j))
  rw [Submodule.ker_mkQ,inf_comm] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq (previous J j) (range (J j))
  rw [previous]
  unfold innerSize codim symbolKernel
  omega

theorem outer_sum [FiniteDimensional K V] (F : ∀ j, V →ₗ[K] Layer K j) (q : ℕ) :
    ∑ j ∈ Finset.range q, outerSize F j = finrank K V - finrank K (orderFlag F q) := by
  induction q with
  | zero => rw [orderFlag,finrank_top,Finset.range_zero,Finset.sum_empty,Nat.sub_self]
  | succ q ih =>
    rw [Finset.sum_range_succ,ih]
    have h := initial_step F q
    have a := (orderFlag F q).finrank_le
    omega

theorem inner_sum [FiniteDimensional K Z] (J : ∀ j, Layer K j →ₗ[K] Z) (q : ℕ) :
    ∑ j ∈ Finset.range q, innerSize J j = finrank K (previous J q) := by
  induction q with
  | zero => rw [previous,finrank_bot,Finset.range_zero,Finset.sum_empty]
  | succ q ih =>
    rw [Finset.sum_range_succ,ih,add_comm,symbol_step]

end
end BiranII
