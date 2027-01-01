import BiranIINativeAffineMarkParameterRing
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! The spectrum of the actual ordered chart coproduct is the product of the actual affine chart
schemes over Spec k. The universal property is proved for arbitrary scheme sources, not only
affine or rational points. This is the same parameter ring used in the native Taylor matrix. No
Hopf algebra or monoidal category import. -/
namespace BiranII.NativeAffineParameterSchemeProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open BiranII.NativeAffineMarkParameterRing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k] {ι : Type u}

private def targetCoefficient {Z : Scheme.{u}} {B : CommRingCat.{u}}
    (f : Z ⟶ Spec B) : B ⟶ Γ(Z,⊤) :=
  ((ΓSpec.adjunction.homEquiv Z (op B)).symm f).unop

private theorem targetCoefficient_injective {Z : Scheme.{u}} {B : CommRingCat.{u}} :
    Function.Injective (targetCoefficient (Z := Z) (B := B)) :=
  fun _ _ h => (ΓSpec.adjunction.homEquiv Z (op B)).symm.injective
    (Quiver.Hom.unop_inj h)

private theorem targetCoefficient_comp_spec {Z : Scheme.{u}} {B C : CommRingCat.{u}}
    (f : Z ⟶ Spec B) (g : C ⟶ B) :
    targetCoefficient (f ≫ Spec.map g) = g ≫ targetCoefficient f :=
  congrArg (fun z => z.unop) (ΓSpec.adjunction.homEquiv_naturality_right_symm f g.op)

def parameterScheme (A : ι → CommAlgCat.{u} k) : Scheme.{u} :=
  Spec (CommRingCat.of (parameterRing A))

def parameterGround (A : ι → CommAlgCat.{u} k) :
    parameterScheme A ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (parameterRing A)))

def parameterProjection (A : ι → CommAlgCat.{u} k) (i : ι) :
    parameterScheme A ⟶ Spec (CommRingCat.of (A i)) :=
  Spec.map (CommRingCat.ofHom (parameterInclusion A i).toRingHom)

theorem parameterProjection_ground (A : ι → CommAlgCat.{u} k) (i : ι) :
    parameterProjection A i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) =
      parameterGround A := by
  have h :
      CommRingCat.ofHom (algebraMap k (A i)) ≫
        CommRingCat.ofHom (parameterInclusion A i).toRingHom =
      CommRingCat.ofHom (algebraMap k (parameterRing A)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (parameterInclusion A i).commutes x
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap k (A i)))
    (CommRingCat.ofHom (parameterInclusion A i).toRingHom)).symm.trans
      (congrArg (fun z => Spec.map z) h)

theorem actual_original_parameter_scheme_product
    (A : ι → CommAlgCat.{u} k) {Z : Scheme.{u}}
    (π : Z ⟶ Spec (CommRingCat.of k))
    (m : ∀ i, Z ⟶ Spec (CommRingCat.of (A i)))
    (hm : ∀ i, m i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) = π) :
    ∃! f : Z ⟶ parameterScheme A, f ≫ parameterGround A = π ∧
      ∀ i, f ≫ parameterProjection A i = m i := by
  let _ : Algebra k Γ(Z,⊤) := (targetCoefficient π).hom.toAlgebra
  let q (i : ι) : A i →ₐ[k] Γ(Z,⊤) :=
    { toRingHom := (targetCoefficient (m i)).hom
      commutes' := fun c => by
        have h := (targetCoefficient_comp_spec (m i)
          (CommRingCat.ofHom (algebraMap k (A i)))).symm.trans
            (congrArg (targetCoefficient (Z := Z)) (hm i))
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) c }
  let Q := parameterPoint A q
  let B : CommRingCat.{u} := CommRingCat.of (parameterRing A)
  let f : Z ⟶ Spec B :=
    (ΓSpec.adjunction.homEquiv Z (op B)) (CommRingCat.ofHom Q.toRingHom).op
  have hF : targetCoefficient f = CommRingCat.ofHom Q.toRingHom := by
    exact congrArg (fun z => z.unop)
      ((ΓSpec.adjunction.homEquiv Z (op B)).symm_apply_apply
        (CommRingCat.ofHom Q.toRingHom).op)
  have hG : f ≫ parameterGround A = π := by
    apply targetCoefficient_injective
    have hCoeff :
        CommRingCat.ofHom (algebraMap k (parameterRing A)) ≫
          CommRingCat.ofHom Q.toRingHom = targetCoefficient π := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact Q.commutes c
    exact (targetCoefficient_comp_spec f (CommRingCat.ofHom
      (algebraMap k (parameterRing A)))).trans
        ((congrArg (fun z : B ⟶ Γ(Z,⊤) =>
          CommRingCat.ofHom (algebraMap k (parameterRing A)) ≫ z) hF).trans hCoeff)
  have hP (i : ι) : f ≫ parameterProjection A i = m i := by
    apply targetCoefficient_injective
    have hCoeff :
        CommRingCat.ofHom (parameterInclusion A i).toRingHom ≫
          CommRingCat.ofHom Q.toRingHom = targetCoefficient (m i) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact parameterPoint_inclusion A q i x
    exact (targetCoefficient_comp_spec f (CommRingCat.ofHom
      (parameterInclusion A i).toRingHom)).trans
        ((congrArg (fun z : B ⟶ Γ(Z,⊤) =>
          CommRingCat.ofHom (parameterInclusion A i).toRingHom ≫ z) hF).trans hCoeff)
  refine ⟨f,⟨hG,hP⟩,?_⟩
  intro g hg
  let R : parameterRing A →ₐ[k] Γ(Z,⊤) :=
    { toRingHom := (targetCoefficient g).hom
      commutes' := fun c => by
        have h := (targetCoefficient_comp_spec g
          (CommRingCat.ofHom (algebraMap k (parameterRing A)))).symm.trans
            (congrArg (targetCoefficient (Z := Z)) hg.1)
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) c }
  have hR : R = Q := parameterPoint_unique A q R (by
    intro i x
    have h := (targetCoefficient_comp_spec g
      (CommRingCat.ofHom (parameterInclusion A i).toRingHom)).symm.trans
        (congrArg (targetCoefficient (Z := Z)) (hg.2 i))
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) x)
  apply targetCoefficient_injective
  calc
    targetCoefficient g = CommRingCat.ofHom R.toRingHom := rfl
    _ = CommRingCat.ofHom Q.toRingHom :=
      congrArg (fun z : parameterRing A →ₐ[k] Γ(Z,⊤) => CommRingCat.ofHom z.toRingHom) hR
    _ = targetCoefficient f := hF.symm

end
end BiranII.NativeAffineParameterSchemeProduct
