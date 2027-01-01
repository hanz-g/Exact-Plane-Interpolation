import EPIPaperICommonApplicationThreeLines

/-! An arbitrary atlas is faithful on every line separately because the given branch is schematically dense. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra


variable [IsIntegral X] [QuasiSeparatedSpace X]

theorem LineAtlas.read_injective (i : Fin (m+1)) : Function.Injective (c.read i) :=
  (c.t.injective c.b).comp ((scalarBasis c.p c.d c.l m i.val).read_injective
    (L:=scalarLine P M L m i.val) ⟨⟨_,c.b⟩⟩)

theorem LineAtlas.rows_injective (m : ℕ) : Function.Injective (c.rows m) := by
  intro x y h
  exact funext fun i => c.read_injective i (congrFun h i)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
