import BiranIIOriginalSecondSelectedCentralFixedResidueSeamRowHOneData
import BiranIIOriginalSecondSelectedCentralFixedResidueSeamHigherZero
import AuditBiranIINativeFiniteUnionComponentCohomologyLiteral
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! On the same actual marked central residue, the original joint map
is bijective in every degree d+2, since the exact actual seam H¹ and all
higher seam cohomology vanish. Its ground-linear equivalence is followed
by the already checked actual component product equivalence. No claim of
vanishing of either the old or inner components is used. -/
namespace BiranII.OriginalCentralHigherJointComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeCohomologyFiniteProduct
open BiranII.OriginalCentralSeamRowHOneData
open BiranII.NativeFiniteUnionComponentCohomology
open BiranII.OriginalSecondSelectedCentralFixedResidueSeamHigherZero
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

def SelectedCentralHigherJointComparison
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

theorem actual_native_selected_central_higher_joint_comparison
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (nV : ι → ℕ)
    (h : SelectedSeamRowHOneData k rX I J M nV)
    (hHigher : SelectedAllSeamsHigherZero I J M) :
    SelectedCentralHigherJointComparison k rX I J M := by
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  obtain ⟨⟨hz,hS⟩,hZ,_hΓ⟩ := h
  obtain ⟨_hFrame,hV⟩ := hHigher
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz
  have hS₀ : S.ShortExact := hS
  have hSeam (q : ℕ) (hq : ∀ i, Subsingleton (Cohomology (nativeUnionSeam I J M i) q)) :
      Subsingleton (Cohomology S.X₃ q) := by
    let F := nativeCohomologyFiniteProductLinearEquiv k (nativeUnionSeam I J M) q
    exact ⟨fun x y => F.injective (funext fun i => (hq i).elim (F x i) (F y i))⟩
  have hSeamHigher (q : ℕ) : Subsingleton (Cohomology S.X₃ (q+2)) :=
    hSeam (q+2) (fun i => hV i q)
  refine fun d : ℕ => ?_
  have h₀ : Subsingleton (Cohomology S.X₃ (d+1)) := by
    cases d with
    | zero => exact hSeam 1 hZ
    | succ d => exact hSeamHigher d
  have h₁ : Subsingleton (Cohomology S.X₃ (d+2)) := hSeamHigher d
  have hB : Function.Bijective (cohomologyMapBaseLinear k X S.f (d+2)) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_f_bijective hS₀ (d+1) (d+2) rfl h₀ h₁
  let e := LinearEquiv.ofBijective (cohomologyMapBaseLinear k X S.f (d+2)) hB
  let E := BiranII.NativeFiniteUnionComponentCohomology.Literal.literal_middle_actual_components k I J M (d+2)
  exact ⟨hB, e.trans E, fun x => rfl⟩

end
end BiranII.OriginalCentralHigherJointComparison
