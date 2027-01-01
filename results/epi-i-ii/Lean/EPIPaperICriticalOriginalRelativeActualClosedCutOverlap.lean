import EPIPaperICriticalOriginalRelativeActualCutOverlap
import EPIPaperICriticalOriginalProperRelativeWeightedLeftHandoff

/-! Base change the genuine same-label Rees overlap to the actual weighted
closed scheme of the original proper full-DVR blowup. No abstract
coverage hypothesis, no reduction to mod t² or a reduced exceptional curve. -/
namespace EPIPaperI.CriticalOriginalRelativeActualClosedCutOverlap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open EPIPaperI.CriticalOriginalProperRelativeWeightedLeftHandoff
open EPIPaperI.CriticalOriginalRelativeActualCutOverlap
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalClosedCutIdeal (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (Spec (CommRingCat.of (Cut p i a))).IdealSheafData :=
  (originalProperRelativeWeighted p hp n).comap (originalProperRelativeMarkedCutMap p hp i a)

def originalClosedCutArrow (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalClosedCutIdeal p hp n i a).subscheme ⟶ (originalProperRelativeWeighted p hp n).subscheme :=
  let J := originalProperRelativeWeighted p hp n
  let f := originalProperRelativeMarkedCutMap p hp i a
  (J.comapIso f).hom ≫ pullback.snd f J.subschemeι

theorem original_closed_cut_over_proper (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    originalClosedCutArrow p hp n i a ≫ (originalProperRelativeWeighted p hp n).subschemeι =
      (originalClosedCutIdeal p hp n i a).subschemeι ≫ originalProperRelativeMarkedCutMap p hp i a := by
  let J := originalProperRelativeWeighted p hp n
  let f := originalProperRelativeMarkedCutMap p hp i a
  change ((J.comapIso f).hom ≫ pullback.snd f J.subschemeι) ≫ J.subschemeι =
    (J.comap f).subschemeι ≫ f
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, J.comapIso_hom_fst f]

instance original_closed_cut_isOpenImmersion (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    IsOpenImmersion (originalClosedCutArrow p hp n i a) := by
  let J := originalProperRelativeWeighted p hp n
  let f := originalProperRelativeMarkedCutMap p hp i a
  let _ : IsOpenImmersion f := by
    change IsOpenImmersion (cutInclusion p i a ≫ originalRelativeTwoOpenLeft p hp)
    infer_instance
  change IsOpenImmersion ((J.comapIso f).hom ≫ pullback.snd f J.subschemeι)
  infer_instance

theorem original_closed_cut_opensRange (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a : Fin 2) :
    (originalClosedCutArrow p hp n i a).opensRange =
      (originalProperRelativeWeighted p hp n).subschemeι ⁻¹ᵁ
        (originalProperRelativeMarkedCutMap p hp i a).opensRange := by
  let J := originalProperRelativeWeighted p hp n
  let f := originalProperRelativeMarkedCutMap p hp i a
  let _ : IsOpenImmersion f := by
    change IsOpenImmersion (cutInclusion p i a ≫ originalRelativeTwoOpenLeft p hp)
    infer_instance
  change ((J.comapIso f).hom ≫ pullback.snd f J.subschemeι).opensRange =
    J.subschemeι ⁻¹ᵁ f.opensRange
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Scheme.Hom.opensRange_pullbackSnd f J.subschemeι

theorem original_closed_cut_preimage_same_label_other_cut (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (i : Fin 10) (a b : Fin 2) :
    originalClosedCutArrow p hp n i a ⁻¹ᵁ (originalClosedCutArrow p hp n i b).opensRange =
      (originalClosedCutIdeal p hp n i a).subschemeι ⁻¹ᵁ
        PrimeSpectrum.basicOpen (cutMap p i a (ratio p i a b)) := by
  let J := originalProperRelativeWeighted p hp n
  let f := originalProperRelativeMarkedCutMap p hp i a
  let g := originalProperRelativeMarkedCutMap p hp i b
  let c := originalClosedCutArrow p hp n i a
  let q := (originalClosedCutIdeal p hp n i a).subschemeι
  let V : (Spec (CommRingCat.of (Cut p i a))).Opens :=
    PrimeSpectrum.basicOpen (cutMap p i a (ratio p i a b))
  have hg : (originalClosedCutArrow p hp n i b).opensRange = J.subschemeι ⁻¹ᵁ g.opensRange :=
    original_closed_cut_opensRange p hp n i b
  have hf : f ⁻¹ᵁ g.opensRange = V :=
    original_proper_cut_preimage_same_label_other_cut p hp i a b
  change c ⁻¹ᵁ (originalClosedCutArrow p hp n i b).opensRange = q ⁻¹ᵁ V
  rw [hg, ← Scheme.Hom.comp_preimage,
    original_closed_cut_over_proper p hp n i a, Scheme.Hom.comp_preimage]
  exact congrArg (fun U : (Spec (CommRingCat.of (Cut p i a))).Opens => q ⁻¹ᵁ U) hf

end
end EPIPaperI.CriticalOriginalRelativeActualClosedCutOverlap
