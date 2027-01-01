import EPIPaperICriticalOriginalProperRelativeMarkedCutsAndRightCover

/-! The exact opposite open of the same label, on the actual proper full-DVR family.
The separator is already a unit on both cuts. Only the original ratio is inverted. -/
namespace EPIPaperI.CriticalOriginalRelativeActualCutOverlap
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeMarkedCutsAndRightCover
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

theorem original_chart_preimage_other_degree_one_open (p : Marks k) (i : Fin 10)
    (a b : Fin 2) :
    inclusion p i a ⁻¹ᵁ
        Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i b) =
      PrimeSpectrum.basicOpen (ratio p i a b) := by
  simpa only [inclusion, ratio, HomogeneousLocalization.Away.isLocalizationElem, pow_one] using
    (Proj.awayι_preimage_basicOpen (reesAlgebra.grade (center p))
      (degreeOne_mem p i a) Nat.one_pos (degreeOne_mem p i b) Nat.one_pos)

theorem original_cut_preimage_same_label_other_cut (p : Marks k) (i : Fin 10)
    (a b : Fin 2) :
    cutInclusion p i a ⁻¹ᵁ (cutInclusion p i b).opensRange =
      PrimeSpectrum.basicOpen (cutMap p i a (ratio p i a b)) := by
  let D : (Proj (reesAlgebra.grade (center p))).Opens :=
    projection p ⁻¹ᵁ PrimeSpectrum.basicOpen (separator p i)
  let B : (Proj (reesAlgebra.grade (center p))).Opens :=
    Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i b)
  let f := cutInclusion p i a
  let ℓ := Spec.map (CommRingCat.ofHom (cutMap p i a))
  have hD : f ⁻¹ᵁ D = ⊤ :=
    top_unique ((Scheme.Hom.preimage_opensRange f).ge.trans
      (f.preimage_mono ((original_cut_opensRange p i a).le.trans inf_le_right)))
  have hB : f ⁻¹ᵁ B = PrimeSpectrum.basicOpen (cutMap p i a (ratio p i a b)) := by
    change (ℓ ≫ inclusion p i a) ⁻¹ᵁ B = _
    rw [Scheme.Hom.comp_preimage]
    change ℓ ⁻¹ᵁ (inclusion p i a ⁻¹ᵁ
      Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i b)) = _
    rw [original_chart_preimage_other_degree_one_open]
    exact SpecMap_preimage_basicOpen (CommRingCat.ofHom (cutMap p i a)) (ratio p i a b)
  have hb : (cutInclusion p i b).opensRange = B ⊓ D := original_cut_opensRange p i b
  calc
    f ⁻¹ᵁ (cutInclusion p i b).opensRange = f ⁻¹ᵁ (B ⊓ D) :=
      congrArg (fun V : (Proj (reesAlgebra.grade (center p))).Opens => f ⁻¹ᵁ V) hb
    _ = f ⁻¹ᵁ B ⊓ f ⁻¹ᵁ D := f.preimage_inf
    _ = _ := by rw [hD, inf_top_eq, hB]

theorem original_proper_cut_preimage_same_label_other_cut (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a b : Fin 2) :
    originalProperRelativeMarkedCutMap p hp i a ⁻¹ᵁ
        (originalProperRelativeMarkedCutMap p hp i b).opensRange =
      PrimeSpectrum.basicOpen (cutMap p i a (ratio p i a b)) := by
  let j := originalRelativeTwoOpenLeft p hp
  let f := cutInclusion p i a
  let g := cutInclusion p i b
  let _ : IsOpenImmersion j := original_proper_relative_left_isOpenImmersion p hp
  let _ : IsOpenImmersion f := originalCutInclusion_isOpenImmersion p i a
  let _ : IsOpenImmersion g := originalCutInclusion_isOpenImmersion p i b
  change (f ≫ j) ⁻¹ᵁ (g ≫ j).opensRange = _
  let V : (Spec (CommRingCat.of (Cut p i a))).Opens :=
    PrimeSpectrum.basicOpen (cutMap p i a (ratio p i a b))
  change (f ≫ j) ⁻¹ᵁ (g ≫ j).opensRange = V
  have h₁ : (f ≫ j) ⁻¹ᵁ (g ≫ j).opensRange =
      f ⁻¹ᵁ (j ⁻¹ᵁ (g ≫ j).opensRange) :=
    Scheme.Hom.comp_preimage f j _
  have h₂ : f ⁻¹ᵁ (j ⁻¹ᵁ (g ≫ j).opensRange) = f ⁻¹ᵁ g.opensRange := by
    rw [Scheme.Hom.opensRange_comp, j.preimage_image_eq]
  have h₃ : f ⁻¹ᵁ g.opensRange = V :=
    original_cut_preimage_same_label_other_cut p i a b
  exact Eq.trans h₁ (Eq.trans h₂ h₃)

end
end EPIPaperI.CriticalOriginalRelativeActualCutOverlap
