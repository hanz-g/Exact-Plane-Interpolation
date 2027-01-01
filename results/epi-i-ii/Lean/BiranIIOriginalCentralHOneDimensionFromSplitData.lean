import BiranIIOriginalSecondSelectedStrictWeightedHOneFinite
import BiranIIOriginalSecondSelectedCentralFixedResidueInnerHOneFinite
import BiranIIOriginalSecondSelectedCentralFixedResidueSeamRowHOneData

namespace BiranII.OriginalCentralHOneDimensionResult
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

def CentralHOneDimensionResult
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (nV : ι → ℕ) : Prop :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let Θ := nativeSelectedClosedLineDifference k I J M
  let C := (∀ i, nativeClosedGlobalLine (I ⊔ J i) M) ⧸ LinearMap.range Θ
  let old := Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1)
  let inner := ∑ i, Module.finrank k
    (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)
  Module.Finite k (Cohomology M 1) ∧
    Module.finrank k (Cohomology M 1) = Module.finrank k C + (old + inner) ∧
    Module.finrank k (Cohomology M 1) + Module.finrank k (LinearMap.range Θ) =
      (∑ i, (nV i+1)) + (old + inner)

end
end BiranII.OriginalCentralHOneDimensionResult

namespace BiranII.OriginalCentralHOneDimensionResult
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeFiniteSchematicUnionHOneDimension
open BiranII.OriginalCentralOldHOneFinite BiranII.OriginalCentralInnerHOneFinite BiranII.OriginalCentralSeamRowHOneData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

/-- The dimension statement for the literal native short exact row. The
    already checked original old/inner finite and seam data are the exact
    inputs; the only new step is the actual seam dimension substitution. -/
theorem actual_native_central_HOne_dimension_from_split_data
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (nV : ι → ℕ)
    (hOld : SelectedOldHOneFinite k (I.subschemeι ≫ rX)
      ((Scheme.Modules.pullback I.subschemeι).obj M))
    (hInner : SelectedInnerHOneFinite k rX J M)
    (hSeam : SelectedSeamRowHOneData k rX I J M nV) :
    CentralHOneDimensionResult k rX I J M nV := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  obtain ⟨⟨hz,hS⟩,hZ,hΓ⟩ := hSeam
  have hO : Module.Finite k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1) := hOld
  have hI : ∀ i, Module.Finite k (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1) :=
    fun i => hInner i
  have hΓf : ∀ i, Module.Finite k (nativeClosedGlobalLine (I ⊔ J i) M) :=
    fun i => (hΓ i).1
  have hΓdim : (∑ i : ι, Module.finrank k (nativeClosedGlobalLine (I ⊔ J i) M)) =
      ∑ i : ι, (nV i+1) :=
    Finset.sum_congr rfl (fun i _ => (hΓ i).2)
  have hDim :=
    actual_native_union_Theta_HOne_finite_finrank k I J M hz hS hZ hΓf hO hI
  let old := Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj M) 1)
  let inner := ∑ i : ι, Module.finrank k (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)
  exact ⟨hDim.1,hDim.2.1,hDim.2.2.trans (congrArg (fun z : ℕ => z + (old + inner)) hΓdim)⟩

end
end BiranII.OriginalCentralHOneDimensionResult
