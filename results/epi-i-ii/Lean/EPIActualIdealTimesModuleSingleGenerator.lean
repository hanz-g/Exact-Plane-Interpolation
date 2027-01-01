import EPISchemeActualIdealTimesModule
import Mathlib.LinearAlgebra.Span.Basic

/-! On an original open with a scalar basis, the raw section product
by a principal section ideal is the singly generated actual submodule.
The ambient sheaf and its inclusion do not change. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeActualIdealTimesModule
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (U : X.Opens)

/-- Native raw product in the actual section module with a principal
coefficient ideal and a fixed actual scalar basis. -/
theorem raw_sectionProduct_eq_single_generator_range
    (a : Γ(X,U)) (s : Γ(M,U)) (ha : a ∈ I.sections U)
    (hI : ∀ b ∈ I.sections U, ∃ r : Γ(X,U), r*a = b)
    (hM : Function.Surjective (fun r : Γ(X,U) => r • s)) :
    (sectionProductPresheaf I M).obj (op U) =
      LinearMap.range (LinearMap.toSpanSingleton Γ(X,U) Γ(M,U) (a • s)) := by
  let f := LinearMap.toSpanSingleton Γ(X,U) Γ(M,U) (a • s)
  change Submodule.span Γ(X,U) (productGenerators I M U) = f.range
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨b,hb,t,rfl⟩ := hw
    obtain ⟨r,hr⟩ := hI b hb
    obtain ⟨c,rfl⟩ := hM t
    refine ⟨r*c,?_⟩
    change (r*c) • (a • s) = b • (c • s)
    calc
      _ = ((r*c)*a) • s := (mul_smul _ _ _).symm
      _ = ((r*a)*c) • s := congrArg (fun z : Γ(X,U) => z • s) (mul_right_comm _ _ _)
      _ = (b*c) • s := congrArg (fun z : Γ(X,U) => (z*c) • s) hr
      _ = _ := mul_smul _ _ _
  · rintro w ⟨r,rfl⟩
    change r • (a • s) ∈ Submodule.span Γ(X,U) (productGenerators I M U)
    apply Submodule.subset_span
    exact ⟨r*a,(I.sections U).mul_mem_left r ha,s,mul_smul _ _ _⟩

end EPI.SchemeActualIdealTimesModule
