import BiranIIFormalScalarFractionTensorDomain
import EPIActualSpecGlobalScalar
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Properties

/-! Actual affine original-k surface chart after the fixed formal
fraction-field scalar extension, with the actual coefficient map q.
The Cartesian comparison uses the literal scheme pullback, not a
new `Spec` stand-in. -/
namespace BiranII.FormalFractionAffineIntegral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.FormalScalarFractionTensorDomain EPI.ActualSpecGlobalScalar
open scoped TensorProduct AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "L" => (FractionRing (PowerSeries k))
local notation "g" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))

theorem actual_formal_fraction_affine_pullback_integral
    {U : Scheme.{u}} [IsAffine U] [IsIntegral U]
    (q : U ⟶ Spec (CommRingCat.of k)) : IsIntegral (pullback q g) := by
  let R : Type u := Γ(U,⊤)
  let c : k →+* R := coefficient q
  let _ : Algebra k R := c.toAlgebra
  let _ : IsDomain R := inferInstanceAs (IsDomain Γ(U,⊤))
  let p := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hq : q = U.isoSpec.hom ≫ p := by
    change q = U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop)
    rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]
  let T := pullback q g
  let j : T ⟶ Spec (CommRingCat.of R) := pullback.fst q g ≫ U.isoSpec.hom
  have HP : IsPullback j (pullback.snd q g) p g := by
    refine (IsPullback.of_hasPullback q g).of_iso (Iso.refl _) U.isoSpec
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp j).symm
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    · exact (Category.comp_id q).trans hq
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
  let e : T ≅ Spec (CommRingCat.of (R ⊗[k] L)) :=
    HP.isoPullback ≪≫ pullbackSpecIso k R L
  let _ : IsDomain (R ⊗[k] L) := actual_formal_fraction_tensor_isDomain k R
  exact IsIntegral.of_isIso e.inv

end
end BiranII.FormalFractionAffineIntegral
