import BiranIIShiftedRows
import BiranIISymbols

/-! Normalized straight collision. Use quotients Z/Z_{j−1} rather
    than choosing a splitting; no excess rows change the generic bound. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z) (q : ℕ)

def collisionSeries (d : ℕ) : V →ₗ[K] Z := (J d).comp (F d)

def normalizedSeries (d : ℕ) : V →ₗ[K] (∀ i : Fin q, Z ⧸ previous J i.val) :=
  LinearMap.pi (fun i => (previous J i.val).mkQ.comp (collisionSeries F J (d+i.val)))

theorem normalized_kernel (x : V) :
    x ∈ ker (normalizedSeries F J q 0) ↔ ∀ j < q, F j x ∈ symbolKernel J j := by
  have e (i : Fin q) : normalizedSeries F J q 0 x i =
      (previous J i.val).mkQ (J i.val (F i.val x)) := by
    change (previous J i.val).mkQ (collisionSeries F J (0+i.val) x) = _
    rw [zero_add]
    rfl
  rw [mem_ker,funext_iff]
  simp only [e,Pi.zero_apply,symbolKernel,mem_ker,comp_apply]
  exact ⟨fun h j hj => h ⟨j,hj⟩,fun h i => h i.val i.isLt⟩

variable [FiniteDimensional K V]
    (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem normalized_bound :
    finrank L (ker (genericMap L (collisionSeries F J))) +
      firstRank (normalizedSeries F J q) ≤ finrank K (ker (normalizedSeries F J q 0)) := by
  refine le_trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) _)
    (first_obstruction L (normalizedSeries F J q))
  refine stacked_kernel L (collisionSeries F J)
    (fun (i : Fin q) d => (previous J i.val).mkQ.comp (collisionSeries F J (d+i.val))) ?_
  intro i
  apply shifted_row_kernel
  intro m hm x
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact previous_le J hm (mem_range_self (J m) (F m x))

end
end BiranII
