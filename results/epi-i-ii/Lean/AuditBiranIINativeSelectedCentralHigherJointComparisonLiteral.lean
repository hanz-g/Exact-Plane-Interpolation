import BiranIINativeSelectedCentralHigherJointComparison

namespace BiranII.OriginalCentralHigherJointComparison.LiteralStatement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeCohomologyFiniteProduct
open BiranII.OriginalCentralSeamRowHOneData BiranII.NativeFiniteUnionComponentCohomology
open BiranII.OriginalSecondSelectedCentralFixedResidueSeamHigherZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

def LiteralSelectedCentralHigherJointComparison
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  ∀ d : ℕ, Function.Bijective (cohomologyMapBaseLinear k X (nativeUnionJointMap I J M) (d+2)) ∧
    ∃ E : Cohomology M (d+2) ≃ₗ[k]
        (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) (d+2) ×
          (∀ i, Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) (d+2))),
      ∀ x, E x =
        BiranII.NativeFiniteUnionComponentCohomology.Literal.literal_middle_actual_components k I J M (d+2)
          (cohomologyMapBaseLinear k X (nativeUnionJointMap I J M) (d+2) x)

theorem literal_native_selected_central_higher_joint_comparison
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (nV : ι → ℕ)
    (h : SelectedSeamRowHOneData k rX I J M nV)
    (hHigher : SelectedAllSeamsHigherZero I J M) :
    LiteralSelectedCentralHigherJointComparison k rX I J M :=
  BiranII.OriginalCentralHigherJointComparison.actual_native_selected_central_higher_joint_comparison k rX I J M nV h hHigher

end
end BiranII.OriginalCentralHigherJointComparison.LiteralStatement
