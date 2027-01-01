import EPIPaperICriticalActualRelativeReesSecondBase

/-! The square-zero chart is the actual pullback chart of the original
relative Rees scheme, with both projections retained. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualMarkedCutSecondOrder EPIPaperI.CriticalActualRelativeReesSecondBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section
universe u
variable {k : Type u} [Field k]

def originalReesToDVR (p : Marks k) :
    Proj (reesAlgebra.grade (center p)) ⟶ Spec (CommRingCat.of (Base k)) :=
  projection p ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : Base k →+* Plane k))

def originalDVRSecond (k : Type u) [Field k] :
    Spec (CommRingCat.of (BaseSecond k)) ⟶ Spec (CommRingCat.of (Base k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (baseSecondIdeal k)))

abbrev OriginalReesSecond (p : Marks k) :=
  pullback (originalReesToDVR p) (originalDVRSecond k)

abbrev originalCutSecondForget (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (cutSecondIdeal p i a)))

abbrev originalCutSecondToBase (p : Marks k) (i : Fin 10) (a : Fin 2) :=
  Spec.map (CommRingCat.ofHom (baseToCutSecond p i a))

theorem original_cut_to_DVR (p : Marks k) (i : Fin 10) (a : Fin 2) :
    cutInclusion p i a ≫ originalReesToDVR p =
      Spec.map (CommRingCat.ofHom (cutBaseMap p i a)) := by
  rw [originalReesToDVR, ← Category.assoc, cutInclusion_projection, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

private theorem second_square_composite (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsPullback (originalCutSecondToBase p i a) (originalCutSecondForget p i a)
      (originalDVRSecond k) (cutInclusion p i a ≫ originalReesToDVR p) := by
  rw [original_cut_to_DVR]
  exact (actual_cut_second_base_cartesian p i a).flip

private theorem second_chart_commutes (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (originalCutSecondForget p i a ≫ cutInclusion p i a) ≫ originalReesToDVR p =
      originalCutSecondToBase p i a ≫ originalDVRSecond k :=
  (Category.assoc _ _ _).trans (second_square_composite p i a).w.symm

def originalCutSecondOpenMap (p : Marks k) (i : Fin 10) (a : Fin 2) :
    Spec (CommRingCat.of (CutSecond p i a)) ⟶ OriginalReesSecond p :=
  pullback.lift (originalCutSecondForget p i a ≫ cutInclusion p i a)
    (originalCutSecondToBase p i a) (second_chart_commutes p i a)

theorem original_cut_second_openMap_readback (p : Marks k) (i : Fin 10) (a : Fin 2) :
    originalCutSecondOpenMap p i a ≫ pullback.fst (originalReesToDVR p) (originalDVRSecond k) =
        originalCutSecondForget p i a ≫ cutInclusion p i a ∧
      originalCutSecondOpenMap p i a ≫ pullback.snd (originalReesToDVR p) (originalDVRSecond k) =
        originalCutSecondToBase p i a :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem original_cut_second_isPullback (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsPullback (originalCutSecondOpenMap p i a) (originalCutSecondForget p i a)
      (pullback.fst (originalReesToDVR p) (originalDVRSecond k)) (cutInclusion p i a) := by
  have h₁ := (original_cut_second_openMap_readback p i a).1
  have h₂ := (original_cut_second_openMap_readback p i a).2
  have hOut : IsPullback
      (originalCutSecondOpenMap p i a ≫ pullback.snd (originalReesToDVR p) (originalDVRSecond k))
      (originalCutSecondForget p i a) (originalDVRSecond k)
      (cutInclusion p i a ≫ originalReesToDVR p) := by
    rw [h₂]
    exact second_square_composite p i a
  exact IsPullback.of_right hOut h₁
    (IsPullback.of_hasPullback (originalReesToDVR p) (originalDVRSecond k)).flip

theorem original_cut_secondOpenMap_isOpenImmersion (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsOpenImmersion (originalCutSecondOpenMap p i a) := by
  let D : CommRingCat := CommRingCat.of (Chart p i a)
  let β : Spec (CommRingCat.of (Cut p i a)) ⟶ Spec D :=
    Spec.map (CommRingCat.ofHom (cutMap p i a))
  let : IsOpenImmersion β := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := D) (coeff p i a (separator p i))
  let : IsOpenImmersion (inclusion p i a) := by
    unfold inclusion
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  have hCut : IsOpenImmersion (cutInclusion p i a) := by
    change IsOpenImmersion (β ≫ inclusion p i a)
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (original_cut_second_isPullback p i a).flip hCut

end
end EPIPaperI.CriticalActualRelativeReesSecondOpenChart
