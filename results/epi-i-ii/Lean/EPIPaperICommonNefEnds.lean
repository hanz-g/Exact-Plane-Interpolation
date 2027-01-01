import EPIPaperICommonNefBetti

/-! In an exact sequence with a curve quotient, sections inject and top cohomology surjects. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]


theorem ends {S : ShortComplex X.Modules} (h : S.ShortExact)
    [Module.Finite K (Cohomology S.X₂ 0)] [Module.Finite K (Cohomology S.X₁ 2)]
    (h₃ : Subsingleton (Cohomology S.X₃ 2)) :
    Module.finrank K (Cohomology S.X₁ 0) ≤ Module.finrank K (Cohomology S.X₂ 0) ∧
    Module.finrank K (Cohomology S.X₂ 2) ≤ Module.finrank K (Cohomology S.X₁ 2) := by
  have := h.mono_f
  constructor
  · apply LinearMap.finrank_le_finrank_of_injective (f:=cohomologyMapBaseLinear K X S.f 0)
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  · apply LinearMap.finrank_le_finrank_of_surjective (f:=cohomologyMapBaseLinear K X S.f 2)
    rw [coe_cohomologyMapBaseLinear]
    exact fun y => (exact_cohomologyMap_cohomologyMap h 2 y).mp (h₃.elim _ _)

variable [pr : X.IsProjectiveOver K]
include pr

theorem supported (d : topologicalKrullDim X ≤ 2)
    {I : X.IdealSheafData} (c : I.IsEffectiveCartier) (L : InvertibleSheaf X) :
    Subsingleton (Cohomology (nativePushPullLine I.subschemeι L.obj) 2) := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := curve_higher K d c (EPI.ActualNormalConnecting.restricted I L.obj) 0
  exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K (EPI.ActualNormalConnecting.restricted I L.obj) 2).injective.subsingleton

end
end EPI.Incidence.Coble.GeometricNef
