import BiranIIOriginalSurfaceAffineLabel
import BiranIIOriginalPrunedOriginCoordinateSpan
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.OpenImmersion

namespace BiranII.OriginalMarkedEtalePrunedAffineChart
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalPointedOriginLocalizedKernel
open BiranII.OriginalPrunedOriginCoordinateSpan
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (p : Spec (CommRingCat.of k) ⟶ Y)
variable (hp : Set.range p ⊆ Set.range v)
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (hpk : p ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
variable [Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))]

theorem actual_original_marked_etale_pruned_affine_chart
    (hzero : ∀ i : Fin 2,
      originalSurfaceAffinePointCoeff v p hp π hv hpk (coord (MvPolynomial.X i)) = 0) :
    let rho := originalSurfaceAffinePointCoeff v p hp π hv hpk
    ∃ (d : A) (hd : rho d = 1),
      let A' := Localization.Away d
      let l : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A) :=
        Spec.map (CommRingCat.ofHom (algebraMap A A'))
      let w : Spec (CommRingCat.of A') ⟶ Y := l ≫ v
      let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway
        (R := CommRingCat.of A) d
      let _ : IsOpenImmersion w := inferInstance
      let coord' : MvPolynomial (Fin 2) k →ₐ[k] A' :=
        (IsScalarTower.toAlgHom k A A').comp coord
      ∃ (hv' : w ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A')))
        (hp' : Set.range p ⊆ Set.range w),
        Set.range w ⊆ Set.range v ∧
        Etale (Spec.map (CommRingCat.ofHom coord'.toRingHom)) ∧
        originalSurfaceAffinePointCoeff w p hp' π hv' hpk = selectedPrunedResidue rho d hd ∧
        RingHom.ker (originalSurfaceAffinePointCoeff w p hp' π hv' hpk).toRingHom =
          Ideal.span (Set.range fun i : Fin 2 => coord' (MvPolynomial.X i)) := by
  intro rho
  obtain ⟨d,hd,hKer⟩ := actual_pruned_origin_coordinate_span_exists coord rho hzero
  refine ⟨d,hd,?_⟩
  intro A' l w hl hw coord'
  let _ : IsOpenImmersion l := hl
  let _ : IsOpenImmersion w := hw
  let rho' := selectedPrunedResidue rho d hd
  have hcomp : rho'.toRingHom.comp (algebraMap A A') = rho.toRingHom :=
    RingHom.ext fun x => selected_pruned_residue_original rho d hd x
  have hr : Spec.map (CommRingCat.ofHom rho'.toRingHom) ≫ l =
      Spec.map (CommRingCat.ofHom rho.toRingHom) := by
    change Spec.map (CommRingCat.ofHom rho'.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A A')) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hcomp]
  have hMark : Spec.map (CommRingCat.ofHom rho'.toRingHom) ≫ w = p := by
    change Spec.map (CommRingCat.ofHom rho'.toRingHom) ≫ (l ≫ v) = p
    rw [← Category.assoc,hr]
    exact original_surface_affine_point_reads_label v p hp π hv hpk
  have hp' : Set.range p ⊆ Set.range w := by
    rintro _ ⟨x,rfl⟩
    refine ⟨Spec.map (CommRingCat.ofHom rho'.toRingHom) x,?_⟩
    exact congrArg (fun f : Spec (CommRingCat.of k) ⟶ Y => f x) hMark
  have hv' : w ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A')) := by
    change (l ≫ v) ≫ π = _
    rw [Category.assoc,hv]
    change Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq k A A']
  have hSub : Set.range w ⊆ Set.range v := by
    rintro _ ⟨x,rfl⟩
    exact ⟨l x,rfl⟩
  have hEta : Etale (Spec.map (CommRingCat.ofHom coord'.toRingHom)) := by
    have hEq : Spec.map (CommRingCat.ofHom coord'.toRingHom) =
        l ≫ Spec.map (CommRingCat.ofHom coord.toRingHom) := by
      change _ = Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ _
      (rw [← Spec.map_comp,← CommRingCat.ofHom_comp]; rfl)
    rw [hEq]
    infer_instance
  have hNamed : originalSurfaceAffinePointCoeff w p hp' π hv' hpk = rho' := by
    apply AlgHom.toRingHom_injective
    have h := Spec.map_injective ((cancel_mono w).mp
      ((original_surface_affine_point_reads_label w p hp' π hv' hpk).trans hMark.symm))
    exact congrArg (fun f : CommRingCat.of A' ⟶ CommRingCat.of k => f.hom) h
  refine ⟨hv',hp',hSub,hEta,hNamed,?_⟩
  rw [hNamed]
  exact hKer

end
end BiranII.OriginalMarkedEtalePrunedAffineChart
