import BiranIINativeLinearShortExtensionDimension
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-! Actual native cohomology rank in the short extension cut out by H⁰(middle)=0 and
H¹(right)=0. Use the already checked finite linear short-extension dimension theorem, on the
real base-linear derived maps of this same native short exact row. -/
namespace EPIPaperI.NativeHOneLeftExactDimension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionHOneDimension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_HOne_left_exact_dimension
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₀ : Subsingleton (Cohomology S.X₂ 0))
    (h₁ : Subsingleton (Cohomology S.X₃ 1))
    [Module.Finite K (Cohomology S.X₃ 0)] [Module.Finite K (Cohomology S.X₂ 1)] :
    Module.Finite K (Cohomology S.X₁ 1) ∧
      Module.finrank K (Cohomology S.X₁ 1) =
        Module.finrank K (Cohomology S.X₃ 0) + Module.finrank K (Cohomology S.X₂ 1) := by
  let _ : Subsingleton (Cohomology S.X₂ 0) := h₀
  let _ : Subsingleton (Cohomology S.X₃ 1) := h₁
  let g₀ := cohomologyMapBaseLinear K X S.g 0
  let δ := cohomologyδBaseLinear K X hS 0 1 rfl
  let f := cohomologyMapBaseLinear K X S.f 1
  let g := cohomologyMapBaseLinear K X S.g 1
  have hEx₀ : Function.Exact g₀ δ := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X hS 0
  have hInj : Function.Injective δ := by
    refine (injective_iff_map_eq_zero δ).mpr ?_
    intro x hx
    obtain ⟨z,hz⟩ := (hEx₀ x).mp hx
    have hz0 : z = 0 := Subsingleton.elim _ _
    exact hz.symm.trans ((congrArg g₀ hz0).trans g₀.map_zero)
  have hEx₁ : Function.Exact δ f := by
    change Function.Exact (cohomologyδBaseLinear K X hS 0 1 rfl)
      (cohomologyMapBaseLinear K X S.f 1)
    rw [coe_cohomologyδBaseLinear K X hS 0 1 rfl,
      coe_cohomologyMapBaseLinear K X S.f 1]
    exact exact_cohomologyδ_cohomologyMap hS 0 1 rfl
  have hEx₂ : Function.Exact f g := by
    change Function.Exact (cohomologyMapBaseLinear K X S.f 1)
      (cohomologyMapBaseLinear K X S.g 1)
    rw [coe_cohomologyMapBaseLinear K X S.f 1, coe_cohomologyMapBaseLinear K X S.g 1]
    exact exact_cohomologyMap_cohomologyMap hS 1
  have hSur : Function.Surjective f := fun y => (hEx₂ y).mp (Subsingleton.elim _ _)
  exact actual_linear_short_extension_finite_finrank K (g := f) ⟨δ,hInj,hEx₁,hSur⟩

end
end EPIPaperI.NativeHOneLeftExactDimension
