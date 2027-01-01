import BiranIITaylorFlag
import BiranIIRowShift
import BiranIIBinary

/-! The leading constraints detected by the scaled tangent-point family. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)
  (g : ∀ j, Layer K j ≃ₗ[K] Layer K j)

def turnSeries (j : ℕ) : V →ₗ[K] Z :=
  (J j).comp ((g j).symm.toLinearMap.comp (F j))

def layerTest (j : ℕ) : V →ₗ[K] (Z ⧸ previous J j) :=
  (previous J j).mkQ.comp (turnSeries F J g j)

def rowTests (q : ℕ) : V →ₗ[K] (∀ i : Fin q, Z ⧸ previous J i.val) :=
  LinearMap.pi fun i => layerTest F J g i.val

def movedKernel (j : ℕ) : Submodule K (Layer K j) :=
  (symbolKernel J j).map (g j).toLinearMap

theorem layer_condition (j : ℕ) (x : V) :
    layerTest F J g j x = 0 ↔ F j x ∈ movedKernel J g j := by
  change (g j).symm (F j x) ∈ symbolKernel J j ↔ F j x ∈ movedKernel J g j
  constructor
  · intro h
    exact ⟨_,h,(g j).apply_symm_apply _⟩
  · rintro ⟨y,hy,he⟩
    change g j y = F j x at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact hy

theorem test_value (q : ℕ) (x : V) :
    x ∈ ker (rowTests F J g q) ↔ ∀ j < q, F j x ∈ movedKernel J g j := by
  rw [mem_ker,funext_iff]
  exact ⟨fun e j hj => (layer_condition F J g j x).mp (e ⟨j,hj⟩),
    fun e i => (layer_condition F J g i.val x).mpr (e i.val i.isLt)⟩

theorem turn_earlier {j i : ℕ} (h : i < j) (x : V) :
    (previous J j).mkQ (turnSeries F J g i x) = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact previous_le J h (mem_range_self (J i) _)

variable [FiniteDimensional K V]
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem all_rows (q : ℕ) :
    detected L (turnSeries F J g) (rowTests F J g q) := by
  apply detects_joint
  intro i
  exact detects_row L (turnSeries F J g) (previous J i.val).mkQ
    (fun _ h => turn_earlier F J g h)

theorem rows_bound (q : ℕ) :
    finrank L (ker (genericMap L (turnSeries F J g))) ≤ finrank K (ker (rowTests F J g q)) :=
  detected_bound L _ _ (all_rows F J g L q)

end
end BiranII
