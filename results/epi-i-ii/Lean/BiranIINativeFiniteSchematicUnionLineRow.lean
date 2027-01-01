import BiranIINativeClosedLineDiagram
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.Data.Fintype.Option

/-! Actual native closed-component and seam products for Paper II Prop. 2.2.
The two arrows use precisely the original native closed restrictions. -/
namespace BiranII.NativeFiniteSchematicUnionLineRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules BiranII.NativeClosedLineDiagram
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {X : Scheme.{u}} {ι : Type w} [Finite ι] (I : X.IdealSheafData)
  (J : ι → X.IdealSheafData) (M : X.Modules)

-- Every original finite marking index is small in the scheme universe;
-- retain its own index type, not a re-labelled Fin n.
theorem native_union_finite_index_small (α : Type w) [Finite α] : Small.{u} α := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact small_map e

def nativeUnionComponent : Option ι → X.Modules
  | none => nativePushPullLine I.subschemeι M
  | some i => nativePushPullLine (J i).subschemeι M

def nativeUnionSeam (i : ι) : X.Modules :=
  nativePushPullLine (I ⊔ J i).subschemeι M

def nativeUnionComponentUnit (o : Option ι) :
    M ⟶ nativeUnionComponent I J M o :=
  match o with
  | none => nativePushPullLineUnit I.subschemeι M
  | some i => nativePushPullLineUnit (J i).subschemeι M

def nativeUnionJointMap : M ⟶ ∏ᶜ nativeUnionComponent I J M :=
  Pi.lift (nativeUnionComponentUnit I J M)

def nativeUnionDifferenceComponent (i : ι) :
    (∏ᶜ nativeUnionComponent I J M) ⟶ nativeUnionSeam I J M i :=
  (Pi.π (nativeUnionComponent I J M) none ≫
    actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M) -
  (Pi.π (nativeUnionComponent I J M) (some i) ≫
    actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M)

def nativeUnionDifferenceMap :
    (∏ᶜ nativeUnionComponent I J M) ⟶ ∏ᶜ nativeUnionSeam I J M :=
  Pi.lift (nativeUnionDifferenceComponent I J M)

theorem actual_native_union_joint_none_app (U : X.Opens) (s : Γ(M,U)) :
    (Pi.π (nativeUnionComponent I J M) none).app U
      ((nativeUnionJointMap I J M).app U s) =
    (nativePushPullLineUnit I.subschemeι M).app U s := by
  change (nativeUnionJointMap I J M ≫ Pi.π (nativeUnionComponent I J M) none).app U s = _
  rw [nativeUnionJointMap,Pi.lift_comp_π]
  rfl

theorem actual_native_union_joint_some_app (U : X.Opens) (s : Γ(M,U)) (i : ι) :
    (Pi.π (nativeUnionComponent I J M) (some i)).app U
      ((nativeUnionJointMap I J M).app U s) =
    (nativePushPullLineUnit (J i).subschemeι M).app U s := by
  change (nativeUnionJointMap I J M ≫ Pi.π (nativeUnionComponent I J M) (some i)).app U s = _
  rw [nativeUnionJointMap,Pi.lift_comp_π]
  rfl

theorem actual_native_union_difference_app (U : X.Opens)
    (s : Γ(∏ᶜ nativeUnionComponent I J M,U)) (i : ι) :
    (Pi.π (nativeUnionSeam I J M) i).app U
      ((nativeUnionDifferenceMap I J M).app U s) =
      (actualClosedLineRestriction (show I ≤ I ⊔ J i from le_sup_left) M).app U
        ((Pi.π (nativeUnionComponent I J M) none).app U s) -
      (actualClosedLineRestriction (show J i ≤ I ⊔ J i from le_sup_right) M).app U
        ((Pi.π (nativeUnionComponent I J M) (some i)).app U s) := by
  change (nativeUnionDifferenceMap I J M ≫ Pi.π (nativeUnionSeam I J M) i).app U s = _
  rw [nativeUnionDifferenceMap,Pi.lift_comp_π]
  rfl

end
end BiranII.NativeFiniteSchematicUnionLineRow
