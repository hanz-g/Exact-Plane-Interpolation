import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Basic.Countable.Basic

/-! The function field of the actual integral finite-type parameter
scheme over a countable field is countable. It is essentially of
finite type by the native scheme theorem, hence a localization of
the actual finitely generated subalgebra, itself the image of a
countable polynomial ring. This does not assume or construct a
countable model of an arbitrary original scheme. -/
namespace BiranII.NativeCountableFunctionField
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_countable_function_field
    (k : Type u) [Field k] [Countable k]
    {T : Scheme.{u}} [IsIntegral T] (p : T ⟶ Spec (.of k))
    [LocallyOfFiniteType p] : Countable T.functionField := by
  let _ : T.Over (Spec (.of k)) := ⟨p⟩
  let _ : LocallyOfFiniteType (T ↘ Spec (.of k)) := ‹LocallyOfFiniteType p›
  let A := Algebra.EssFiniteType.subalgebra k T.functionField
  have hA : Algebra.FiniteType k A := inferInstanceAs
    (Algebra.FiniteType k (Algebra.EssFiniteType.subalgebra k T.functionField))
  obtain ⟨n,φ,hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'').mp hA
  let _ : Countable (Fin n →₀ ℕ) :=
    Countable.of_equiv (Fin n → ℕ) Finsupp.equivFunOnFinite.symm
  let _ : Countable (MvPolynomial (Fin n) k) :=
    inferInstanceAs (Countable (AddMonoidAlgebra k (Fin n →₀ ℕ)))
  let _ : Countable A := hφ.countable
  let M : Submonoid A := Algebra.EssFiniteType.submonoid k T.functionField
  let _ : IsLocalization M T.functionField := inferInstanceAs
    (IsLocalization (Algebra.EssFiniteType.submonoid k T.functionField) T.functionField)
  exact (IsLocalization.mk'_surjective (S := T.functionField) (M := M)).countable

end
end BiranII.NativeCountableFunctionField
