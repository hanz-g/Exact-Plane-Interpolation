import BiranIINativeFiniteSchematicUnionTheta
import BiranIINativeHOneCokernelRange
import BiranIINativeCohomologyFiniteProduct

/-! Actual Mayer–Vietoris short extension for the genuine finite closed
union row. The symbol Θ is the literal old-minus-inner restriction.
Only H¹ of the actual seams vanishes; no assumption on H¹ of old or
vertical components, no Euler characteristic or properness premise. -/
namespace BiranII.NativeFiniteSchematicUnionHOne
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativeFiniteSchematicUnionLineRow
open BiranII.NativeSelectedClosedLineLinearEqualizer
open BiranII.NativeFiniteSchematicUnionTheta BiranII.NativeCohomologyFiniteProduct
open BiranII.NativeHOneCokernelRange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
variable {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData) (M : X.Modules)

theorem actual_native_union_Theta_HOne_short_extension
    (hz : nativeUnionJointMap I J M ≫ nativeUnionDifferenceMap I J M = 0)
    (hS : (ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz).ShortExact)
    (hZ : ∀ i, Subsingleton (Cohomology (nativeUnionSeam I J M i) 1)) :
    let C := (∀ i, nativeClosedGlobalLine (I ⊔ J i) M) ⧸
      LinearMap.range (nativeSelectedClosedLineDifference k I J M)
    let G := ∀ o : Option ι, Cohomology (nativeUnionComponent I J M o) 1
    let m : Cohomology M 1 →ₗ[k] G :=
      (nativeCohomologyFiniteProductLinearEquiv k (nativeUnionComponent I J M) 1).toLinearMap.comp
        (cohomologyMapBaseLinear k X (nativeUnionJointMap I J M) 1)
    ∃ i : C →ₗ[k] Cohomology M 1,
      Function.Injective i ∧ Function.Exact i m ∧ Function.Surjective m := by
  intro C G m
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz
  have hS₀ : S.ShortExact := hS
  let a := actualNativeUnionThetaCokernelEquiv k I J M
  let j := actualNativeHOneCokernelInclusion k S hS₀
  let E := nativeCohomologyFiniteProductLinearEquiv k (nativeUnionComponent I J M) 1
  let F := nativeCohomologyFiniteProductLinearEquiv k (nativeUnionSeam I J M) 1
  have hSeam : Subsingleton (Cohomology S.X₃ 1) :=
    ⟨fun x y => F.injective (funext fun i => (hZ i).elim (F x i) (F y i))⟩
  have hSur : Function.Surjective (cohomologyMapBaseLinear k X S.f 1) := by
    intro y
    obtain ⟨x,hx⟩ := (exact_cohomologyMap_cohomologyMap hS₀ 1 y).mp (hSeam.elim _ 0)
    exact ⟨x,by simpa only [coe_cohomologyMapBaseLinear] using hx⟩
  have hInj : Function.Injective j :=
    actual_native_HOne_cokernel_range_injective k S hS₀
  have hEx : Function.Exact j (cohomologyMapBaseLinear k X S.f 1) :=
    actual_native_HOne_cokernel_range_exact k S hS₀
  refine ⟨j.comp a.symm.toLinearMap,hInj.comp a.symm.injective,?_,E.surjective.comp hSur⟩
  intro z
  constructor
  · intro hz'
    have hz₀ : cohomologyMapBaseLinear k X S.f 1 z = 0 :=
      E.injective (hz'.trans E.map_zero.symm)
    obtain ⟨q,hq⟩ := (hEx z).mp hz₀
    refine ⟨a q,?_⟩
    calc
      (j.comp a.symm.toLinearMap) (a q) = j (a.symm (a q)) := rfl
      _ = j q := congrArg j (a.symm_apply_apply q)
      _ = z := hq
  · rintro ⟨q,hq⟩
    have hz₀ : cohomologyMapBaseLinear k X S.f 1 z = 0 :=
      (hEx z).mpr ⟨a.symm q,hq⟩
    exact (congrArg E hz₀).trans E.map_zero

end
end BiranII.NativeFiniteSchematicUnionHOne
