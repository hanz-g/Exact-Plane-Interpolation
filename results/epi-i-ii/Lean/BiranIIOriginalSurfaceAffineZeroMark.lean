import BiranIIOriginalSurfaceAffineLabel
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial

/-! The labelled point at parameter zero in the product, with affine map induced by the given
open immersion into Y. -/
namespace BiranII.OriginalSurfaceAffineZeroMark
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel
set_option autoImplicit false
noncomputable section
universe u

section Base

variable (k : Type u) [Field k]

def originalParameterProjection :
    Spec (CommRingCat.of (Polynomial k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

theorem original_zero_parameter_over_base :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))) ≫
      originalParameterProjection k = 𝟙 (Spec (CommRingCat.of k)) := by
  let c := CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)
  let e := CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))
  have h : c ≫ e = 𝟙 (CommRingCat.of k) :=
    CommRingCat.hom_ext (Polynomial.eval₂RingHom_comp_C (RingHom.id k) (0 : k))
  change Spec.map e ≫ Spec.map c = _
  exact (Spec.map_comp c e).symm.trans ((congrArg Spec.map h).trans (Spec.map_id _))

end Base

section Chart

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}

def originalSurfaceAffineParameterMap
    (v : Spec (CommRingCat.of A) ⟶ Y) (π : Y ⟶ Spec (CommRingCat.of k))
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    Spec (CommRingCat.of (Polynomial A)) ⟶ pullback π (originalParameterProjection k) := by
  let cA := CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)
  let ck := CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)
  let a := CommRingCat.ofHom (algebraMap k A)
  let aP := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A))
  have h : ck ≫ aP = a ≫ cA :=
    CommRingCat.hom_ext (Polynomial.mapRingHom_comp_C (algebraMap k A))
  refine pullback.lift (Spec.map cA ≫ v) (Spec.map aP) ?_
  calc
    (Spec.map cA ≫ v) ≫ π = Spec.map cA ≫ (v ≫ π) := Category.assoc _ _ _
    _ = Spec.map cA ≫ Spec.map a := congrArg (Spec.map cA ≫ ·) hv
    _ = Spec.map (a ≫ cA) := (Spec.map_comp a cA).symm
    _ = Spec.map (ck ≫ aP) := congrArg Spec.map h.symm
    _ = _ := Spec.map_comp ck aP

end Chart

section Mark

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {Y : Scheme.{u}} (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (p : Spec (CommRingCat.of k) ⟶ Y) (hp : Set.range p ⊆ Set.range v)
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (hpk : p ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem actual_affine_zero_mark_projects_to_surface :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom (0 : k))) ≫ (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ≫ v) = p := by
  let r : A →ₐ[k] k := originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)
  let e := CommRingCat.ofHom (Polynomial.eval₂RingHom r.toRingHom (0 : k))
  let c := CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)
  have h : c ≫ e = CommRingCat.ofHom r.toRingHom :=
    CommRingCat.hom_ext (Polynomial.eval₂RingHom_comp_C r.toRingHom (0 : k))
  have hc : Spec.map e ≫ Spec.map c = Spec.map (CommRingCat.ofHom r.toRingHom) :=
    (Spec.map_comp c e).symm.trans (congrArg Spec.map h)
  exact (Category.assoc (Spec.map e) (Spec.map c) v).symm.trans
    ((congrArg (· ≫ v) hc).trans
      (original_surface_affine_point_reads_label
        (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)))

theorem actual_affine_zero_mark_projects_to_parameter :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom (0 : k))) ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A))) =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))) := by
  let r : A →ₐ[k] k := originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)
  let a : k →+* A := algebraMap k A
  let aP := CommRingCat.ofHom (Polynomial.mapRingHom a)
  let e := CommRingCat.ofHom (Polynomial.eval₂RingHom r.toRingHom (0 : k))
  let e0 := CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))
  have hr :
      (Polynomial.eval₂RingHom r.toRingHom (0 : k)).comp (Polynomial.mapRingHom a) =
        Polynomial.eval₂RingHom (RingHom.id k) (0 : k) := by
    apply Polynomial.ringHom_ext
    · intro b
      change Polynomial.eval₂ r.toRingHom 0 ((Polynomial.C b).map a) =
        Polynomial.eval₂ (RingHom.id k) 0 (Polynomial.C b)
      simp only [Polynomial.map_C, Polynomial.eval₂_C, RingHom.id_apply]
      exact (r.commutes b).trans (Algebra.algebraMap_self_apply b)
    · change Polynomial.eval₂ r.toRingHom 0 ((Polynomial.X : Polynomial k).map a) =
        Polynomial.eval₂ (RingHom.id k) 0 Polynomial.X
      simp only [Polynomial.map_X, Polynomial.eval₂_X]
  have h : aP ≫ e = e0 := CommRingCat.hom_ext hr
  change Spec.map e ≫ Spec.map aP = Spec.map e0
  exact (Spec.map_comp aP e).symm.trans (congrArg Spec.map h)

theorem actual_affine_zero_mark_is_original_product_mark :
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom (0 : k))) ≫ originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv) =
      pullback.lift p
        (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))))
        (hpk.trans (original_zero_parameter_over_base k).symm) := by
  let t := originalParameterProjection k
  let q := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
      (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom (0 : k)))
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let z := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))
  let h : p ≫ π = z ≫ t := hpk.trans (original_zero_parameter_over_base k).symm
  have j₁ : j ≫ pullback.fst π t =
      Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ≫ v := by
    dsimp only [j, originalSurfaceAffineParameterMap]
    exact pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd π t =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k A))) := by
    dsimp only [j, originalSurfaceAffineParameterMap]
    exact pullback.lift_snd _ _ _
  change q ≫ j = pullback.lift p z h
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) j₁).trans
      ((actual_affine_zero_mark_projects_to_surface
        (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).trans
        (pullback.lift_fst p z h).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) j₂).trans
      ((actual_affine_zero_mark_projects_to_parameter
        (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).trans
        (pullback.lift_snd p z h).symm))

end Mark
end
end BiranII.OriginalSurfaceAffineZeroMark
