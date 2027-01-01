import TauCeti.AlgebraicGeometry.CartierDivisor.Sheaf
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.LinearAlgebra.Dimension.Free

/-! The actual native rational coordinates of a complete Cartier
linear system on a proper integral scheme. The finite base-field
basis comes from the actual sections of the line. Its rational images
remain linearly independent over the base field and span the actual
Cartier rational-sections submodule over the global functions. -/
namespace EPI.NativeCartierRationalSectionBasis
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
  [X.Over (Spec (CommRingCat.of k))] [Nonempty (⊤ : X.Opens)]

/-- The base-linear map is the native rational-section inclusion
followed by the actual function-field readback, with no chosen
trivialization of the line. -/
def nativeCartierRationalRead (D : Scheme.CartierDivisor X) :
    Γ(D.sheaf,⊤) →ₗ[k] X.functionField := by
  let f : Γ(D.sheaf,⊤) →ₗ[Γ(X,⊤)] X.functionField :=
    (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).toLinearMap.comp
      (Scheme.Modules.Hom.appₗ D.sheafι ⊤)
  refine
    { toFun := f
      map_add' := f.map_add
      map_smul' := ?_ }
  intro a t
  change f (a • t) = a • f t
  calc
    _ = f (baseRingToGlobalSections k X a • t) :=
      congrArg f (base_smul_globalSections k X D.sheaf a t)
    _ = baseRingToGlobalSections k X a • f t := f.map_smul _ _
    _ = a • f t := by
      change X.germToFunctionField ⊤ (baseRingToGlobalSections k X a) * f t =
        Scheme.baseRingToFunctionField k X a * f t
      exact congrArg (fun c : X.functionField => c * f t)
        (Scheme.baseRingToFunctionField_apply k X a).symm

theorem actual_native_cartier_rational_read_apply (D : Scheme.CartierDivisor X)
    (t : Γ(D.sheaf,⊤)) :
    nativeCartierRationalRead k D t =
      Scheme.rationalFunctionsEquiv (⊤ : X.Opens)
        (Scheme.Modules.Hom.app D.sheafι ⊤ t) := rfl

theorem actual_native_cartier_rational_read_injective (D : Scheme.CartierDivisor X) :
    Function.Injective (nativeCartierRationalRead k D) := by
  intro s t h
  apply D.sheafι_app_injective ⊤
  apply (Scheme.rationalFunctionsEquiv (⊤ : X.Opens)).injective
  exact h

/-- An actual complete linear system has a finite native basis, whose
unrescaled rational images both keep independence and span the
literal Cartier rational-section submodule. This is the source
family for common-denominator and primitive-gcd reduction. -/
theorem actual_native_cartier_rational_section_basis
    [IsProper (X ↘ Spec (CommRingCat.of k))] (D : Scheme.CartierDivisor X) :
    ∃ b : Module.Basis (Fin (Module.finrank k Γ(D.sheaf,⊤))) k Γ(D.sheaf,⊤),
      LinearIndependent k (fun i => nativeCartierRationalRead k D (b i)) ∧
      Submodule.span Γ(X,⊤)
        (Set.range (fun i => Scheme.Modules.Hom.app D.sheafι ⊤ (b i))) =
        D.sections ⊤ := by
  classical
  let _ : D.sheaf.IsFinitePresentation :=
    Scheme.Modules.isFinitePresentation_of_isInvertible D.sheaf
  let _ : Module.Finite k (Cohomology D.sheaf 0) :=
    finite_cohomology_of_isProper k D.sheaf 0
  let _ : Module.Finite k Γ(D.sheaf,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X D.sheaf)
  let b := Module.finBasis k Γ(D.sheaf,⊤)
  refine ⟨b,b.linearIndependent.map' (nativeCartierRationalRead k D)
    (LinearMap.ker_eq_bot.mpr (actual_native_cartier_rational_read_injective k D)),?_⟩
  let f := Scheme.Modules.Hom.appₗ D.sheafι (⊤ : X.Opens)
  let V : Submodule Γ(X,⊤) Γ(Scheme.rationalFunctions X,⊤) :=
    Submodule.span Γ(X,⊤) (Set.range (fun i => f (b i)))
  change V = D.sections ⊤
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact D.sheafι_app_mem ⊤ (b i)
  · intro t ht
    let s := Scheme.CartierDivisor.sectionMk t ht
    have hs : f s = t := Scheme.CartierDivisor.sheafι_app_sectionMk t ht
    have hsum : f s = ∑ i, baseRingToGlobalSections k X (b.repr s i) • f (b i) := by
      calc
        _ = f (∑ i, b.repr s i • b i) := congrArg f (b.sum_repr s).symm
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [base_smul_globalSections k X D.sheaf, f.map_smul]
    rw [← hs,hsum]
    apply Submodule.sum_mem
    intro i _
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

end
end EPI.NativeCartierRationalSectionBasis
