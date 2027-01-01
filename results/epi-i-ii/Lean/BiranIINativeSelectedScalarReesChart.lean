import BiranIINativeFlatReesCoeffBaseChange
import Mathlib.RingTheory.Flat.Stability

/-! On a marked affine Rees arm of the original K-fiber, scalar restriction
along the selected field k is its actual scheme pullback and the center is
extended inside the literal affine tensor ring. -/
namespace BiranII.NativeSelectedScalarReesChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open reesAlgebra
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

open BiranII.NativeFlatReesCoeffBaseChange

theorem actual_native_rees_chart_selected_scalar_pullback
    {K k B : Type u} [CommRing K] [Field k] [CommRing B]
    [Algebra K k] [Algebra K B] [Module.Flat K k] (I : Ideal B) :
    let T := B ⊗[K] k
    let J := I.map (algebraMap B T)
    let a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K k))
    let b : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K B))
    let jK : CommRingCat.of k ⟶ CommRingCat.of T :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : k →+* T)
    let q := Proj.toSpecCoeff (grade I) ≫ b
    let q' := Proj.toSpecCoeff (grade J) ≫ Spec.map jK
    ∃ l : Proj (grade J) ⟶ Proj (grade I), IsPullback l q' q a ∧
      ∃ e : Proj (grade J) ≅ pullback q a,
        e.hom ≫ pullback.fst q a = l ∧ e.hom ≫ pullback.snd q a = q' := by
  intro T J a b jK q q'
  let cB : CommRingCat.of B ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap B T)
  let _ : Module.Flat B T := Module.Flat.baseChange K B k
  have Hbase : IsPullback (Spec.map cB) (Spec.map jK) b a :=
    isPullback_SpecMap_of_isPushout
      (CommRingCat.ofHom (algebraMap K B)) (CommRingCat.ofHom (algebraMap K k))
      cB jK (CommRingCat.isPushout_tensorProduct K B k)
  obtain ⟨e,_he,HC⟩ := actual_native_flat_rees_coefficient_cartesian (S := T) I
  have H := HC.paste_vert Hbase
  exact ⟨_,H,H.isoPullback,H.isoPullback_hom_fst,H.isoPullback_hom_snd⟩

end
end BiranII.NativeSelectedScalarReesChart
