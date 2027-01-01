import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Mathlib.AlgebraicGeometry.FunctionField

/-! Original II Prop2.1 central curve contribution: the actual finite
schematic union of the original central component ideals equals the
whole original fibre. Any actual integral central closed curve lies
in at least one of those components (select by the image of its
generic point), and for EVERY such component the same curve factors
as a native closed immersion into that very marked component. This
also preserves overlapping attaching lines. No reduced-support
replacement of either original component or actual curve. -/
namespace BiranII.NativeOriginalCentralCurveFactorsComponent
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_central_curve_factors_component
    {X C : Scheme.{u}} [IsIntegral C] (f : C ⟶ X) [IsClosedImmersion f]
    {ι : Type w} [Finite ι] (I : ι → X.IdealSheafData)
    (hUnion : (⨅ i, I i) = ⊥) :
    (∃ i, f (genericPoint C) ∈ (I i).support) ∧
      ∀ i, f (genericPoint C) ∈ (I i).support →
        ∃ j : C ⟶ (I i).subscheme,
          IsClosedImmersion j ∧ j ≫ (I i).subschemeι = f := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hLe (i : ι) : (∏ l, I l) ≤ I i := by
    rw [← Finset.mul_prod_erase Finset.univ I (Finset.mem_univ i)]
    intro U
    change (I i).ideal U * (∏ l ∈ Finset.univ.erase i, I l).ideal U ≤ (I i).ideal U
    exact Ideal.mul_le_left
  have hZero : (∏ l, I l) = ⊥ := le_bot_iff.mp ((le_iInf hLe).trans_eq hUnion)
  have hCover : (⋃ i, ((I i).support : Set X)) = Set.univ :=
    (coe_support_prod I).symm.trans
      (congrArg (fun A : X.IdealSheafData => (A.support : Set X)) hZero)
  have hGen : f (genericPoint C) ∈ ⋃ i, ((I i).support : Set X) := by
    rw [hCover]
    exact Set.mem_univ _
  refine ⟨Set.mem_iUnion.mp hGen,fun i hi => ?_⟩
  have hRange : Set.range f ⊆ ((I i).support : Set X) := by
    rintro _ ⟨x,rfl⟩
    exact ((genericPoint_specializes x).map f.continuous).mem_closed (I i).support.isClosed hi
  have hRad := vanishingIdeal_le_ker_of_range_subset f (Z := (I i).support) hRange
  rw [vanishingIdeal_support] at hRad
  have hLeKer : I i ≤ f.ker := (I i).le_radical.trans hRad
  have hKer : (I i).subschemeι.ker ≤ f.ker := by
    rw [ker_subschemeι]
    exact hLeKer
  let j := IsClosedImmersion.lift (I i).subschemeι f hKer
  have hj : j ≫ (I i).subschemeι = f := IsClosedImmersion.lift_fac _ _ _
  let _ : IsClosedImmersion (j ≫ (I i).subschemeι) :=
    hj.symm ▸ inferInstanceAs (IsClosedImmersion f)
  exact ⟨j,IsClosedImmersion.of_comp_isClosedImmersion j (I i).subschemeι,hj⟩

end
end BiranII.NativeOriginalCentralCurveFactorsComponent
