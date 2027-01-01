import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties

/-! Each original selected affine chart is nonempty, a domain and of
finite type over the actual original ground. Nonemptiness is supplied
by the actual selected field-valued mark, and integrality/finite type
are inherited from the actual integral finite-type surface. -/
namespace BiranII.NativeOriginalMarkChartDomain
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_original_mark_chart_domain_finiteType {k F : Type u}
    [Field k] [Field F] [Algebra k F]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : CommAlgCat.{u} k) (v : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion v]
    (hv : v ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) (q : A →ₐ[k] F) :
    Nonempty (Spec (CommRingCat.of A)) ∧ IsDomain A ∧ Algebra.FiniteType k A := by
  have hN : Nonempty (Spec (CommRingCat.of A)) :=
    ⟨PrimeSpectrum.comap q.toRingHom (⊥ : PrimeSpectrum F)⟩
  let _ : Nonempty (Spec (CommRingCat.of A)) := hN
  have hInt : IsIntegral (Spec (CommRingCat.of A)) := isIntegral_of_isOpenImmersion v
  have hD : IsDomain A := (affine_isIntegral_iff (CommRingCat.of A)).1 hInt
  have hFt : LocallyOfFiniteType (v ≫ p) := inferInstance
  rw [hv] at hFt
  have hR : (algebraMap k A).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hFt
  exact ⟨hN,hD,RingHom.finiteType_algebraMap.1 hR⟩
end
end BiranII.NativeOriginalMarkChartDomain
