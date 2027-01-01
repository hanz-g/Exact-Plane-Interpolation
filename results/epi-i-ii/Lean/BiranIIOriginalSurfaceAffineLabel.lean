import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! For the actual open chart selected in the original surface, construct the
coefficient map from the named point by the open lift. This does not equate
that open chart with any separately supplied étale coordinate chart. -/
namespace BiranII.OriginalSurfaceAffineLabel
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {Y : Scheme.{u}} (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (p : Spec (CommRingCat.of k) ⟶ Y) (hp : Set.range p ⊆ Set.range v)

omit [Algebra k A] in
private theorem spec_preimage_open_lift_comp :
    Spec.map (Spec.preimage (IsOpenImmersion.lift v p hp)) ≫ v = p :=
  (congrArg (fun a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A) =>
    a ≫ v) (Spec.map_preimage (IsOpenImmersion.lift v p hp))).trans
    (IsOpenImmersion.lift_fac v p hp)

def originalSurfaceAffinePointCoeff
    (π : Y ⟶ Spec (CommRingCat.of k))
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hpk : p ≫ π = 𝟙 (Spec (CommRingCat.of k))) : A →ₐ[k] k := by
  let b := CommRingCat.ofHom (algebraMap k A)
  let r := Spec.preimage (IsOpenImmersion.lift v p hp)
  have hr : Spec.map r ≫ v = p := spec_preimage_open_lift_comp (v := v) (p := p) (hp := hp)
  have hBase : Spec.map r ≫ Spec.map b = 𝟙 (Spec (CommRingCat.of k)) := by
    calc
      Spec.map r ≫ Spec.map b = Spec.map r ≫ (v ≫ π) :=
        congrArg (Spec.map r ≫ ·) hv.symm
      _ = (Spec.map r ≫ v) ≫ π := (Category.assoc _ _ _).symm
      _ = p ≫ π := congrArg (· ≫ π) hr
      _ = _ := hpk
  have hb : b ≫ r = 𝟙 (CommRingCat.of k) :=
    Spec.map_injective ((Spec.map_comp b r).trans (hBase.trans (Spec.map_id _).symm))
  let rRing : A →+* k := r.hom
  have hRing : rRing.comp (algebraMap k A) = RingHom.id k :=
    (CommRingCat.hom_comp b r).symm.trans
      ((congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom) hb).trans
        CommRingCat.hom_id)
  have ha (a : k) : rRing.toFun ((algebraMap k A).toFun a) = a :=
    congrArg (fun f : k →+* k => f.toFun a) hRing
  refine { rRing with commutes' := ?_ }
  intro a
  change rRing.toFun ((algebraMap k A).toFun a) = algebraMap k k a
  exact (ha a).trans (Algebra.algebraMap_self_apply a).symm

variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (hpk : p ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem original_surface_affine_point_coeff_is_open_lift :
    (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom =
      (Spec.preimage (IsOpenImmersion.lift v p hp)).hom := rfl

theorem original_surface_affine_point_reads_label :
    Spec.map (CommRingCat.ofHom (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom) ≫ v = p := by
  have hc : CommRingCat.ofHom (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom =
      Spec.preimage (IsOpenImmersion.lift v p hp) :=
    CommRingCat.hom_ext (original_surface_affine_point_coeff_is_open_lift
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk))
  exact (congrArg (fun a : CommRingCat.of A ⟶ CommRingCat.of k =>
    Spec.map a ≫ v) hc).trans (spec_preimage_open_lift_comp (v := v) (p := p) (hp := hp))

end
end BiranII.OriginalSurfaceAffineLabel
