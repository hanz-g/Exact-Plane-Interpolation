import EPIPaperICriticalOriginalRelativeClosedCoefficientOnPolynomialCut
import EPIPaperICriticalOriginalRelativeClosedWeightedPolynomialCover
import EPIPaperICriticalOriginalThickLaurentLeftMap

/-! Structural global sections of the actual weighted closed scheme
are determined by all twenty original polynomial-cut restrictions.
Each pair from one label agrees on its genuine Laurent overlap. -/
namespace EPIPaperI.CriticalOriginalRelativeClosedTopChartDetection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalRelativeActualThickCutScheme
open EPIPaperI.CriticalOriginalRelativeThickPolynomialOverlap
open EPIPaperI.CriticalOriginalRelativeActualThickLaurentScheme
open EPIPaperI.CriticalOriginalRelativeActualReesRatioReciprocal
open EPIPaperI.CriticalOriginalRelativeThickLaurentAffineReadback
open EPIPaperI.CriticalOriginalThickLaurentLeftMap
open EPIPaperI.CriticalOriginalRelativeClosedCoefficientOnPolynomialCut
open EPIPaperI.CriticalOriginalRelativeClosedWeightedPolynomialCover
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem original_affine_readback_of_top_composite {A B : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec A ⟶ Spec B) (g : Spec B ⟶ X) :
    (g.appTop ≫ (Scheme.ΓSpecIso B).hom) ≫ originalAffineReadback f =
      (f ≫ g).appTop ≫ (Scheme.ΓSpecIso A).hom := by
  change (g.appTop ≫ (Scheme.ΓSpecIso B).hom) ≫
    (((Scheme.ΓSpecIso B).inv ≫ f.appTop) ≫ (Scheme.ΓSpecIso A).hom) = _
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Iso.hom_inv_id_assoc]

theorem original_weighted_closed_top_chart_pair_compatible (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2)
    (s : Γ((originalProperRelativeWeighted p hp n).subscheme, ⊤)) :
    (originalThickLaurentCoeffMap k (n i)).hom
        ((originalClosedPolynomialCutTopReadback p hp n i a).hom s) =
      (originalAffineReadback (originalThickLaurentRight p hp n i a)).hom
        ((originalClosedPolynomialCutTopReadback p hp n i (other a)).hom s) := by
  let Q := originalThickCutPolynomialRing k (n i)
  let L := originalThickLaurentRing k (n i)
  let Z := (originalProperRelativeWeighted p hp n).subscheme
  let f := originalClosedCutPolynomialArrow p hp n i a
  let g := originalClosedCutPolynomialArrow p hp n i (other a)
  let ℓ := originalThickLaurentLeft k (n i)
  let r := originalThickLaurentRight p hp n i a
  have h := (original_thick_laurent_square p hp n i a).w
  have ht : (ℓ ≫ f).appTop ≫ (Scheme.ΓSpecIso L).hom =
      (r ≫ g).appTop ≫ (Scheme.ΓSpecIso L).hom :=
    congrArg (fun u : Spec L ⟶ Z => u.appTop ≫ (Scheme.ΓSpecIso L).hom) h
  replace ht : (f.appTop ≫ (Scheme.ΓSpecIso Q).hom) ≫ originalAffineReadback ℓ =
      (g.appTop ≫ (Scheme.ΓSpecIso Q).hom) ≫ originalAffineReadback r :=
    (original_affine_readback_of_top_composite ℓ f).trans
      (ht.trans (original_affine_readback_of_top_composite r g).symm)
  have hl : originalAffineReadback ℓ = originalThickLaurentCoeffMap k (n i) :=
    original_thick_laurent_left_affine_readback k (n i)
  rw [hl] at ht
  exact congrArg (fun γ : Γ(Z, ⊤) ⟶ L => γ.hom s) ht

theorem original_weighted_closed_top_from_actual_chart_readbacks (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (s t : Γ((originalProperRelativeWeighted p hp n).subscheme, ⊤))
    (h : ∀ (i : Fin 10) (a : Fin 2), (originalClosedPolynomialCutTopReadback p hp n i a).hom s =
      (originalClosedPolynomialCutTopReadback p hp n i a).hom t) :
    s = t := by
  let Z := (originalProperRelativeWeighted p hp n).subscheme
  let U : Fin 10 × Fin 2 → Z.Opens := fun c =>
    originalClosedCutPolynomialArrow p hp n c.1 c.2 ''ᵁ ⊤
  have hcover : (⊤ : Z.Opens) ≤ ⨆ c, U c := by
    intro y _
    obtain ⟨i, a, z, hz⟩ := original_weighted_closed_covered_by_polynomial_cuts p hp n y
    have hy : y ∈ U (i, a) := by
      change y ∈ originalClosedCutPolynomialArrow p hp n i a ''ᵁ ⊤
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact ⟨z, hz⟩
    exact (show (U (i, a)).carrier ⊆ (⨆ c, U c).carrier from le_iSup U (i, a)) hy
  apply Z.sheaf.eq_of_locally_eq' U ⊤ (fun c => homOfLE (le_top : U c ≤ ⊤)) hcover
  intro c
  let f := originalClosedCutPolynomialArrow p hp n c.1 c.2
  let A := Spec (originalThickCutPolynomialRing k (n c.1))
  let v : U c ⟶ (⊤ : Z.Opens) := homOfLE le_top
  have hU : U c ≤ f.opensRange := by
    change f ''ᵁ (⊤ : A.Opens) ≤ f.opensRange
    exact (f.image_top_eq_opensRange).le
  let _ : IsIso (f.app (U c)) := f.isIso_app _ hU
  have hf : f.appTop.hom s = f.appTop.hom t :=
    (Scheme.ΓSpecIso (originalThickCutPolynomialRing k (n c.1))).commRingCatIsoToRingEquiv.injective
      (h c.1 c.2)
  let α := A.presheaf.map ((TopologicalSpace.Opens.map f.base).map v).op
  have hnat : Z.presheaf.map v.op ≫ f.app (U c) = f.appTop ≫ α :=
    f.naturality v.op
  change (Z.presheaf.map v.op).hom s = (Z.presheaf.map v.op).hom t
  have hs := congrArg (fun β : Γ(Z, ⊤) ⟶ Γ(A, f ⁻¹ᵁ U c) => β.hom s) hnat
  have ht := congrArg (fun β : Γ(Z, ⊤) ⟶ Γ(A, f ⁻¹ᵁ U c) => β.hom t) hnat
  exact (asIso (f.app (U c))).commRingCatIsoToRingEquiv.injective
    (hs.trans ((congrArg α.hom hf).trans ht.symm))

end
end EPIPaperI.CriticalOriginalRelativeClosedTopChartDetection
