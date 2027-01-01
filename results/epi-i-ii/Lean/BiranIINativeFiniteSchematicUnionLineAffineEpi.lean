import BiranIINativeFiniteSchematicUnionLineRow
import BiranIINativeAffineSeamDifferenceSurjective
import BiranIINativeModuleProductSections

/-! The local epi of the very same sheaf difference; every component's
actual quotient restriction lifts its own seam section on the common
affine native frame. A global-section epi is not asserted. -/
namespace BiranII.NativeFiniteSchematicUnionLineAffineEpi
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineFramedRestriction
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeAffineSeamDifferenceSurjective
open BiranII.NativeModuleProductSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_union_difference_affine_surjective
    {X : Scheme.{u}} {ι : Type w} [Finite ι]
    (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (U : X.affineOpens) (s : Γ(M,U.val))
    (hFrame : ∀ K : X.IdealSheafData,
      Function.Bijective (actualClosedLineFramedValue K M U s)) :
    Function.Surjective ((nativeUnionDifferenceMap I J M).app U.val) := by
  let _ : Small.{u} ι := native_union_finite_index_small ι
  let _ : Small.{u} (Option ι) := native_union_finite_index_small (Option ι)
  intro z
  obtain ⟨p,hp⟩ := actual_native_affine_seam_difference_surjective I J M U s hFrame
    (fun i => (Pi.π (nativeUnionSeam I J M) i).app U.val z)
  let c : ∀ o : Option ι, Γ(nativeUnionComponent I J M o,U.val) :=
    fun o => match o with
    | none => p.1
    | some i => p.2 i
  obtain ⟨w,hw⟩ := (actual_native_module_product_sections_bijective
    (nativeUnionComponent I J M) U.val).2 c
  refine ⟨w,(actual_native_module_product_sections_bijective
    (nativeUnionSeam I J M) U.val).1 ?_⟩
  funext i
  have h₀ : (Pi.π (nativeUnionComponent I J M) none).app U.val w = p.1 :=
    congrFun hw none
  have h₁ : (Pi.π (nativeUnionComponent I J M) (some i)).app U.val w = p.2 i :=
    congrFun hw (some i)
  change (Pi.π (nativeUnionSeam I J M) i).app U.val ((nativeUnionDifferenceMap I J M).app U.val w) =
    (Pi.π (nativeUnionSeam I J M) i).app U.val z
  rw [actual_native_union_difference_app I J M U.val w i,h₀,h₁]
  exact congrFun hp i

end
end BiranII.NativeFiniteSchematicUnionLineAffineEpi
