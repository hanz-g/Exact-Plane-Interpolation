import BiranIIOriginalSurfaceAffineParameterOpen
import BiranIIOriginalAbsoluteAffineTauCenter
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Restriction of the kernel of the actual single label (p,0) to the actual
affine chart of the product, with its literal ΓSpec coordinate ring.
No global finite-center or blowup assertion. -/
namespace BiranII.OriginalSurfaceAffineParameterMarkKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen
set_option autoImplicit false
noncomputable section
universe u

private theorem ideal_sheaf_of_spec_kernel {R S : CommRingCat.{u}} (e : R ⟶ S) :
    (Spec.map e).ker = Scheme.IdealSheafData.ofIdealTop
      ((RingHom.ker e.hom).map (Scheme.ΓSpecIso R).inv.hom) := by
  let se := (Spec.map e).appTop
  let eR := Scheme.ΓSpecIso R
  let eS := Scheme.ΓSpecIso S
  have hi : Function.Injective eS.hom.hom :=
    (ConcreteCategory.bijective_of_isIso eS.hom).1
  have hh : (se ≫ eS.hom).hom = e.hom.comp eR.hom.hom := by
    change ((Spec.map e).appTop ≫ (Scheme.ΓSpecIso S).hom).hom = _
    rw [Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp]
  have hk : RingHom.ker se.hom = (RingHom.ker e.hom).map eR.inv.hom := by
    calc
      _ = RingHom.ker (se ≫ eS.hom).hom :=
        (RingHom.ker_comp_of_injective se.hom hi).symm
      _ = (RingHom.ker e.hom).comap eR.hom.hom := by
        rw [hh, RingHom.comap_ker]
      _ = _ := Ideal.comap_symm eR.symm.commRingCatIsoToRingEquiv
  exact (Scheme.ker_of_isAffine (Spec.map e)).trans
    (congrArg Scheme.IdealSheafData.ofIdealTop hk)

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (p : Spec (CommRingCat.of k) ⟶ Y) (hp : Set.range p ⊆ Set.range v)
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (hpk : p ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem actual_surface_affine_parameter_mark_kernel :
    ((pullback.lift p
      (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))))
      (hpk.trans (original_zero_parameter_over_base k).symm)).ker.comap
      (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv))) =
    Scheme.IdealSheafData.ofIdealTop
      ((((RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)).toRingHom).map Polynomial.C) ⊔
        Ideal.span ({Polynomial.X} : Set (Polynomial A))).map
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom) := by
  let r : A →ₐ[k] k := originalSurfaceAffinePointCoeff
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)
  let e := CommRingCat.ofHom (Polynomial.eval₂RingHom r.toRingHom (0 : k))
  let j := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  let t := originalParameterProjection k
  let z := Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))
  let ht : p ≫ π = z ≫ t := hpk.trans (original_zero_parameter_over_base k).symm
  let m := pullback.lift p z ht
  have hm : Spec.map e ≫ j = m :=
    actual_affine_zero_mark_is_original_product_mark
      (v := v) (p := p) (π := π) (hp := hp) (hv := hv) (hpk := hpk)
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  have H : IsPullback (Spec.map e) (𝟙 (Spec (CommRingCat.of k))) j m :=
    IsPullback.of_vert_isIso_mono ⟨hm.trans (Category.id_comp m).symm⟩
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let b := pullback.fst π t ≫ π
  have hmb : m ≫ b = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc m (pullback.fst π t) π).symm.trans
      ((congrArg (· ≫ π) (pullback.lift_fst p z ht)).trans hpk)
  let _ : IsClosedImmersion m := isClosedImmersion_of_comp_eq_id b m hmb
  have hS : m.ker.comap j = (Spec.map e).ker := by
    calc
      _ = (pullback.fst j m).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion m j).symm
      _ = (H.isoPullback.hom ≫ pullback.fst j m).ker :=
        (Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom (pullback.fst j m)).symm
      _ = _ := congrArg (fun f : Spec (CommRingCat.of k) ⟶
        Spec (CommRingCat.of (Polynomial A)) => f.ker) H.isoPullback_hom_fst
  change m.ker.comap j = _
  rw [hS, ideal_sheaf_of_spec_kernel]
  change Scheme.IdealSheafData.ofIdealTop
    ((RingHom.ker (Polynomial.eval₂RingHom r.toRingHom (0 : k))).map
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv.hom) = _
  rw [BiranII.OriginalAbsoluteAffineTauCenter.actual_absolute_affine_tau_center]

end
end BiranII.OriginalSurfaceAffineParameterMarkKernel
