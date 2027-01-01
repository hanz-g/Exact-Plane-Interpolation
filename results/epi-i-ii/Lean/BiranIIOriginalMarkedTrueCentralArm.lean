import BiranIIOriginalMarkedCentralTauOpen
import Mathlib.AlgebraicGeometry.Limits

/-! Marked-point lift to the actual original central fiber and its actual
τ-chart pullback. Both arrows are fixed by the original Rees model. This
does not identify the entire affine chart with the pullback scheme. -/
namespace BiranII.OriginalMarkedTrueCentralArm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalMarkedCentralTauOpen

set_option autoImplicit false

noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R)

abbrev originalParameterSpecialization :
    Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))))

abbrev originalMarkedFirstFiber : Scheme.{u} :=
  pullback (firstDNCFirstBlowupToParameterSpec τ) (originalParameterSpecialization τ)

abbrev originalMarkedFirstFiberToProj :
    originalMarkedFirstFiber τ ⟶ Proj (ReesG (firstDNCOriginalCenter τ)) :=
  pullback.fst (firstDNCFirstBlowupToParameterSpec τ) (originalParameterSpecialization τ)

abbrev originalMarkedFirstFiberToResidue :
    originalMarkedFirstFiber τ ⟶ Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) :=
  pullback.snd (firstDNCFirstBlowupToParameterSpec τ) (originalParameterSpecialization τ)

variable (hτ : τ ≠ 0) (q : Fin 2 → R)

def markedSectionIntoOriginalFirstFiber :
    Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) ⟶ originalMarkedFirstFiber τ := by
  refine pullback.lift (originalParameterSpecialization τ ≫
    firstDNCMarkedSectionInFirstBlowup τ hτ q) (𝟙 _) ?_
  calc
    _ = originalParameterSpecialization τ ≫
      (firstDNCMarkedSectionInFirstBlowup τ hτ q ≫ firstDNCFirstBlowupToParameterSpec τ) :=
      Category.assoc _ _ _
    _ = originalParameterSpecialization τ ≫ 𝟙 (Spec (.of R)) :=
      congrArg (fun f : Spec (.of R) ⟶ Spec (.of R) =>
        originalParameterSpecialization τ ≫ f) (firstDNCMarkedSection_isSectionOverParameter τ hτ q)
    _ = _ := (Category.comp_id _).trans (Category.id_comp _).symm

theorem marked_section_first_fiber_to_proj :
    markedSectionIntoOriginalFirstFiber τ hτ q ≫ originalMarkedFirstFiberToProj τ =
      originalParameterSpecialization τ ≫ firstDNCMarkedSectionInFirstBlowup τ hτ q :=
  pullback.lift_fst _ _ _

theorem marked_section_first_fiber_to_residue :
    markedSectionIntoOriginalFirstFiber τ hτ q ≫ originalMarkedFirstFiberToResidue τ =
      𝟙 (Spec (.of (R ⧸ Ideal.span ({τ} : Set R)))) :=
  pullback.lift_snd _ _ _

abbrev originalMarkedFirstFiberTauArm : Scheme.{u} :=
  pullback (firstDNCActualTauChartι τ hτ) (originalMarkedFirstFiberToProj τ)

abbrev originalMarkedFirstFiberTauArmToAmbient :
    originalMarkedFirstFiberTauArm τ hτ ⟶ Spec (.of (firstDNCActualTauChart τ hτ)) :=
  pullback.fst (firstDNCActualTauChartι τ hτ) (originalMarkedFirstFiberToProj τ)

abbrev originalMarkedFirstFiberTauArmToFiber :
    originalMarkedFirstFiberTauArm τ hτ ⟶ originalMarkedFirstFiber τ :=
  pullback.snd (firstDNCActualTauChartι τ hτ) (originalMarkedFirstFiberToProj τ)

def markedSectionIntoOriginalFirstFiberTauArm :
    Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) ⟶ originalMarkedFirstFiberTauArm τ hτ := by
  refine pullback.lift
    (Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ))))
    (markedSectionIntoOriginalFirstFiber τ hτ q) ?_
  exact (actual_marked_specialization_factors_through_closed_tau τ hτ q).symm.trans
    (marked_section_first_fiber_to_proj τ hτ q).symm

theorem marked_section_tau_arm_to_ambient :
    markedSectionIntoOriginalFirstFiberTauArm τ hτ q ≫
      originalMarkedFirstFiberTauArmToAmbient τ hτ =
    Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ))) :=
  pullback.lift_fst _ _ _

theorem marked_section_tau_arm_to_first_fiber :
    markedSectionIntoOriginalFirstFiberTauArm τ hτ q ≫
      originalMarkedFirstFiberTauArmToFiber τ hτ =
    markedSectionIntoOriginalFirstFiber τ hτ q :=
  pullback.lift_snd _ _ _

end
end BiranII.OriginalMarkedTrueCentralArm
