import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Data.Set.Countable

/-! Countable coefficient subfield inside the given actual
algebraically closed field. Start from the closure of the union
of the literal ring-hom image and the supplied countable set,
then take its relative algebraic closure IN the same K. Both
cardinality bounds are native, and the original hom factors
through the literal inclusion by codRestrict. No geometric model
or replacement ambient field is assumed. -/
namespace BiranII.NativeCountableAlgClosedSubfield
open Cardinal
open scoped Cardinal
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_countable_algClosed_subfield
    (A : Type v) [CommRing A] [Countable A]
    (K : Type u) [Field K] [IsAlgClosed K]
    (φ : A →+* K) (s : Set K) (hs : s.Countable) :
    ∃ k₀ : Subfield K, Countable k₀ ∧ IsAlgClosed k₀ ∧
      s ⊆ (k₀ : Set K) ∧ Function.Injective k₀.subtype ∧
      ∃ hφ : ∀ a, φ a ∈ k₀, k₀.subtype.comp (φ.codRestrict k₀ hφ) = φ := by
  classical
  let t : Set K := Set.range φ ∪ s
  have ht : t.Countable := (Set.countable_range φ).union hs
  let _ : Countable t := ht.to_subtype
  let F : Subfield K := Subfield.closure t
  let _ : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max t).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))
  let C := algebraicClosure F K
  let k₀ : Subfield K := C.toSubfield
  have hCount : Countable k₀ := by
    change Countable C
    exact Cardinal.mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max F C).trans
        (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hClosed : IsAlgClosed k₀ := by
    change IsAlgClosed C
    exact IsAlgClosure.isAlgClosed F
  have hF : (F : Set K) ⊆ (k₀ : Set K) := by
    intro x hx
    change x ∈ C
    exact C.algebraMap_mem ⟨x,hx⟩
  have hs₀ : s ⊆ (k₀ : Set K) := fun _ hx =>
    hF (Subfield.subset_closure (Or.inr hx))
  have hφ : ∀ a, φ a ∈ k₀ := fun a =>
    hF (Subfield.subset_closure (Or.inl ⟨a,rfl⟩))
  refine ⟨k₀,hCount,hClosed,hs₀,k₀.subtype_injective,hφ,?_⟩
  ext a
  rfl

end
end BiranII.NativeCountableAlgClosedSubfield
