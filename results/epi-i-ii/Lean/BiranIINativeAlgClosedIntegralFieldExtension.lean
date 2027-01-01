import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! The actual integral closed-curve base change over an algebraically
closed ground is integral, without smoothness of the curve and without
assuming geometric integrality. The projection is the actual field
base change. On each actual pulled-back affine chart containing the
chosen point, its ring is the tensor product of two domains over the
algebraically closed field, using the official Cartesian Spec iso. -/
namespace BiranII.NativeAlgClosedIntegralFieldExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_algclosed_integral_field_extension
    (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    {C : Scheme.{u}} [IsIntegral C] (p : C ⟶ Spec (CommRingCat.of k)) :
    IsIntegral (pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  classical
  let a := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let X := pullback p a
  let g : X ⟶ C := pullback.fst p a
  let _ : GeometricallyIrreducible a :=
    TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
  let _ : GeometricallyIrreducible g :=
    inferInstanceAs (GeometricallyIrreducible (pullback.fst p a))
  let _ : UniversallyOpen g :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen)
      (IsPullback.of_hasPullback p a).flip inferInstance
  have hIr : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace g g.isOpenMap
  let 𝒰 : X.OpenCover := C.affineOpenCover.openCover.pullback₂ g
  have hStalk (y : X) : _root_.IsReduced (X.presheaf.stalk y) := by
    obtain ⟨i,z,rfl⟩ := 𝒰.exists_eq y
    let R := C.affineOpenCover.X i
    let j : Spec R ⟶ C := C.affineOpenCover.f i
    let z' : ↥(pullback j g : Scheme.{u}) := z
    let _ : Nonempty (Spec R) := ⟨pullback.fst j g z'⟩
    let _ : IsOpenImmersion j := C.affineOpenCover.map_prop i
    let _ : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
    let _ : IsDomain R := (affine_isIntegral_iff R).mp inferInstance
    obtain ⟨φ,hφ⟩ := Spec.map_surjective (j ≫ p)
    let _ : Algebra k R := φ.hom.toAlgebra
    have hφ' : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k R)) := hφ.symm
    let _ : IsDomain (R ⊗[k] K) := TauCeti.isDomain_tensorProduct_of_isAlgClosed R K
    let e : pullback j g ≅ Spec (CommRingCat.of (R ⊗[k] K)) :=
      pullbackRightPullbackFstIso p a j ≪≫
        pullback.congrHom hφ' (rfl : a = a) ≪≫ pullbackSpecIso k R K
    let _ : IsReduced (𝒰.X i) :=
      show IsReduced (pullback j g) from isReduced_of_isOpenImmersion e.hom
    exact isReduced_of_injective _
      (asIso ((𝒰.f i).stalkMap z)).commRingCatIsoToRingEquiv.injective
  have hRed : IsReduced X := @isReduced_of_isReduced_stalk X hStalk
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨hIr,hRed⟩

end
end BiranII.NativeAlgClosedIntegralFieldExtension
