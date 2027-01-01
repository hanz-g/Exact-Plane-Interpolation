import EPINativeClosedSubschemeTransport
import BiranIINativeMarkedThickeningOpen
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The true thickened closed mark on an actual scheme, when its
selected point factors through an affine open, is literally the
Spec of the corresponding affine jet quotient, with the same
inclusion and coefficient map. -/
namespace BiranII.NativeMarkedFatPointAffineQuotient
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData BiranII.NativeMarkedThickeningOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_Spec_mark_power_ker
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (d : ℕ) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker φ.hom) ^ d)))).ker =
      (Spec.map φ).ker ^ d := by
  rw [Scheme.Hom.ker_Spec_map, Scheme.Hom.ker_Spec_map]
  change ofIdealTop ((RingHom.ker (Ideal.Quotient.mk (RingHom.ker φ.hom ^ d))).map
    (Scheme.ΓSpecIso R).inv.hom) =
    (ofIdealTop ((RingHom.ker φ.hom).map (Scheme.ΓSpecIso R).inv.hom)) ^ d
  rw [Ideal.mk_ker,Ideal.map_pow,ofIdealTop_pow]

theorem actual_native_marked_fat_point_affine_quotient
    {R S : CommRingCat.{u}} {E : Scheme.{u}} (φ : R ⟶ S)
    (m : Spec S ⟶ E) [IsClosedImmersion m]
    (j : Spec R ⟶ E) [IsOpenImmersion j]
    (h : Spec.map φ ≫ j = m) (d : ℕ) :
    let J := m.ker ^ d
    let C := CommRingCat.of (R ⧸ (RingHom.ker φ.hom ^ d))
    let q : Spec C ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom ^ d)))
    ∃ e : Spec C ≅ J.subscheme, e.hom ≫ J.subschemeι = q ≫ j := by
  intro J C q
  have hQ : q.ker = J.comap j :=
    (actual_native_Spec_mark_power_ker φ d).trans
      (actual_native_mark_kernel_comap_of_factor m j (Spec.map φ) h d).symm
  let _ : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨e₁,h₁⟩ := actual_native_mark_thickening_open_iso m j (Spec.map φ) h d
  let e₀ : Spec C ≅ (J.comap j).subscheme :=
    asIso q.toImage ≪≫ eqToIso (congrArg (fun L : (Spec R).IdealSheafData => L.subscheme) hQ)
  have h₀ : e₀.hom ≫ (J.comap j).subschemeι = q := by
    change (q.toImage ≫ (eqToIso _).hom) ≫ (J.comap j).subschemeι = q
    rw [Category.assoc,EPI.NativeClosedSubschemeTransport.sameIdeal_subschemeι hQ]
    exact q.toImage_imageι
  refine ⟨e₀ ≪≫ e₁,?_⟩
  change (e₀.hom ≫ e₁.hom) ≫ J.subschemeι = q ≫ j
  rw [Category.assoc,h₁,← Category.assoc,h₀]

end
end BiranII.NativeMarkedFatPointAffineQuotient
