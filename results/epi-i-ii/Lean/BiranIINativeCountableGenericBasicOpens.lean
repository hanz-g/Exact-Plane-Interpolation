import BiranIINativeCountableFunctionField
import Mathlib.AlgebraicGeometry.FunctionField

/-! A single actual affine chart of the given integral countable-field
model yields a countable family of all its nonzero principal opens.
Each is nonempty; their common points on the original scheme are
exactly its own generic point. This family depends only on that
actual model, not on any individual line class or curve. -/
namespace BiranII.NativeCountableGenericBasicOpens
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_countable_generic_basic_opens
    (k : Type u) [Field k] [Countable k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] :
    ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U ∧
      Countable Γ(X,U) ∧
      (∀ d : {f : Γ(X,U) // f ≠ 0}, X.basicOpen d.1 ≠ ⊥) ∧
      (∀ x : X, x = genericPoint X ↔
        ∀ d : {f : Γ(X,U) // f ≠ 0}, x ∈ X.basicOpen d.1) := by
  classical
  obtain ⟨U,hU,hηU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let _ : Nonempty U := ⟨⟨genericPoint X,hηU⟩⟩
  let _ : Countable X.functionField :=
    BiranII.NativeCountableFunctionField.actual_native_countable_function_field k p
  have hC : Countable Γ(X,U) := (X.germToFunctionField_injective U).countable
  have hNonempty (d : {f : Γ(X,U) // f ≠ 0}) : X.basicOpen d.1 ≠ ⊥ :=
    fun h => d.2 ((AlgebraicGeometry.basicOpen_eq_bot_iff d.1).mp h)
  have hη (W : X.Opens) (hW : W ≠ ⊥) : genericPoint X ∈ W := by
    obtain ⟨y,hy⟩ := (Opens.ne_bot_iff_nonempty W).mp hW
    exact ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
      ⟨y, Set.mem_univ y, hy⟩
  refine ⟨U,hU,hηU,hC,hNonempty,?_⟩
  intro x
  constructor
  · intro hx d
    rw [hx]
    exact hη _ (hNonempty d)
  · intro hx
    have hall (W : X.Opens) (hW : W ≠ ⊥) : x ∈ W := by
      obtain ⟨f,hLe,hMem⟩ := hU.exists_basicOpen_le
        ⟨genericPoint X,hη W hW⟩ hηU
      have hf : f ≠ 0 := by
        intro he
        rw [he, X.basicOpen_zero U] at hMem
        exact hMem
      exact hLe (hx ⟨f,hf⟩)
    have hd : Dense ({x} : Set X) := by
      apply dense_iff_inter_open.mpr
      intro W hW hNe
      let V : X.Opens := ⟨W,hW⟩
      have hv : V ≠ ⊥ := (Opens.ne_bot_iff_nonempty V).mpr hNe
      exact ⟨x,hall V hv,Set.mem_singleton x⟩
    exact (show IsGenericPoint x (Set.univ : Set X) from hd.closure_eq).eq
      (genericPoint_spec X)

end
end BiranII.NativeCountableGenericBasicOpens
