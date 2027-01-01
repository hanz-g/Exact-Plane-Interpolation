import EPIPaperICriticalActualRelativeReesMarkedCover
import EPIPaperICriticalActualRelativeReesSecondOpenChart

/-! Pull the same actual cover back along the same closed square-zero base
change. The marked parts are the proved native Cut/(t²) open immersions. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondMarkedCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesCutRange EPIPaperI.CriticalActualMarkedCutSecondOrder
open EPIPaperI.CriticalActualRelativeReesOffCenterArm EPIPaperI.CriticalActualRelativeReesMarkedCover
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open scoped AlgebraicGeometry

noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev originalSecondForget (p : Marks k) :
    OriginalReesSecond p ⟶ Proj (reesAlgebra.grade (center p)) :=
  pullback.fst (originalReesToDVR p) (originalDVRSecond k)

def originalSecondMarkedOpen (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (OriginalReesSecond p).Opens :=
  let _ : IsOpenImmersion (originalCutSecondOpenMap p i a) :=
    original_cut_secondOpenMap_isOpenImmersion p i a
  (originalCutSecondOpenMap p i a).opensRange

theorem original_second_cut_range_readback (p : Marks k) (i : Fin 10) (a : Fin 2) :
    originalSecondMarkedOpen p i a = (originalSecondForget p) ⁻¹ᵁ (cutInclusion p i a).opensRange := by
  let _ : IsOpenImmersion (originalCutSecondOpenMap p i a) :=
    original_cut_secondOpenMap_isOpenImmersion p i a
  have H := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (original_cut_second_isPullback p i a).flip (⊤ : (Spec (CommRingCat.of (Cut p i a))).Opens)
  simpa only [originalSecondMarkedOpen, Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using H

def originalSecondOffCenterOpen (p : Marks k) : (OriginalReesSecond p).Opens :=
  (originalSecondForget p) ⁻¹ᵁ ((projection p) ⁻¹ᵁ relativeCenterComplement p)

def originalSecondCover (p : Marks k) :
    (Fin 10 × Fin 2) ⊕ Unit → (OriginalReesSecond p).Opens
  | .inl (i, a) => originalSecondMarkedOpen p i a
  | .inr _ => originalSecondOffCenterOpen p

theorem original_second_cover_single_preimage (p : Marks k) (b : (Fin 10 × Fin 2) ⊕ Unit) :
    originalSecondCover p b = (originalSecondForget p) ⁻¹ᵁ (originalRelativeMarkedCover p b) := by
  rcases b with ⟨i,a⟩ | w
  · exact original_second_cut_range_readback p i a
  · rfl

theorem original_second_marked_and_off_center_cover (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    (⨆ b, originalSecondCover p b) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  have hy : originalSecondForget p x ∈ ⨆ b, originalRelativeMarkedCover p b :=
    (original_relative_marked_cover p hp).ge trivial
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hy
  refine Opens.mem_iSup.mpr ⟨b, ?_⟩
  rw [original_second_cover_single_preimage]
  exact hb

end
end EPIPaperI.CriticalActualRelativeReesSecondMarkedCover
