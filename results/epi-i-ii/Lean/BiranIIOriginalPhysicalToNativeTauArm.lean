import BiranIIOriginalPhysicalTauParameter
import BiranIIOriginalMarkedTrueCentralArm

/-! The canonical forward morphism from the original physical closed τ
chart to the literal native τ-arm pullback. Its ambient and residue
projections fix it uniquely; this does not assert an isomorphism. -/
namespace BiranII.OriginalPhysicalToNativeTauArm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalMarkedTrueCentralArm
open BiranII.OriginalPhysicalTauParameter

set_option autoImplicit false

noncomputable section
universe u
variable {R : Type u} [CommRing R] (τ : R) (hτ : τ ≠ 0)

abbrev physicalTauClosedToAmbient :
    Spec (.of (tauClosedRing τ hτ)) ⟶ Spec (.of (firstDNCActualTauChart τ hτ)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (tauParameterCut τ hτ)))

abbrev physicalTauClosedToResidue :
    Spec (.of (tauClosedRing τ hτ)) ⟶ Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) :=
  Spec.map (CommRingCat.ofHom (originalPhysicalTauResidueCoeff τ hτ))

def physicalTauClosedToOriginalFirstFiber :
    Spec (.of (tauClosedRing τ hτ)) ⟶ originalMarkedFirstFiber τ :=
  pullback.lift (physicalTauClosedToAmbient τ hτ ≫ firstDNCActualTauChartι τ hτ)
    (physicalTauClosedToResidue τ hτ) (original_physical_tau_chart_parameter_square τ hτ)

def physicalTauClosedToOriginalTauArm :
    Spec (.of (tauClosedRing τ hτ)) ⟶ originalMarkedFirstFiberTauArm τ hτ :=
  pullback.lift (physicalTauClosedToAmbient τ hτ) (physicalTauClosedToOriginalFirstFiber τ hτ)
    (pullback.lift_fst _ _ _).symm

abbrev nativeTauArmToResidue :
    originalMarkedFirstFiberTauArm τ hτ ⟶ Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) :=
  originalMarkedFirstFiberTauArmToFiber τ hτ ≫ originalMarkedFirstFiberToResidue τ

theorem physical_tau_to_original_tau_arm_to_ambient :
    physicalTauClosedToOriginalTauArm τ hτ ≫ originalMarkedFirstFiberTauArmToAmbient τ hτ =
      physicalTauClosedToAmbient τ hτ :=
  pullback.lift_fst _ _ _

theorem physical_tau_to_original_tau_arm_to_fiber :
    physicalTauClosedToOriginalTauArm τ hτ ≫ originalMarkedFirstFiberTauArmToFiber τ hτ =
      physicalTauClosedToOriginalFirstFiber τ hτ :=
  pullback.lift_snd _ _ _

theorem physical_tau_to_original_tau_arm_to_residue :
    physicalTauClosedToOriginalTauArm τ hτ ≫ nativeTauArmToResidue τ hτ =
      physicalTauClosedToResidue τ hτ := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ originalMarkedFirstFiberToResidue τ)
      (physical_tau_to_original_tau_arm_to_fiber τ hτ)).trans (pullback.lift_snd _ _ _))

private theorem original_tau_arm_map_ext {S : Scheme.{u}}
    {a b : S ⟶ originalMarkedFirstFiberTauArm τ hτ}
    (hAmbient : a ≫ originalMarkedFirstFiberTauArmToAmbient τ hτ =
      b ≫ originalMarkedFirstFiberTauArmToAmbient τ hτ)
    (hResidue : a ≫ nativeTauArmToResidue τ hτ = b ≫ nativeTauArmToResidue τ hτ) :
    a = b := by
  let r := originalMarkedFirstFiberTauArmToFiber τ hτ
  let l := originalMarkedFirstFiberTauArmToAmbient τ hτ
  let p := originalMarkedFirstFiberToProj τ
  let s := originalMarkedFirstFiberToResidue τ
  let j := firstDNCActualTauChartι τ hτ
  have hCom : l ≫ j = r ≫ p := pullback.condition
  have hProj (c : S ⟶ originalMarkedFirstFiberTauArm τ hτ) :
      (c ≫ r) ≫ p = (c ≫ l) ≫ j :=
    (Category.assoc c r p).trans
      ((congrArg (c ≫ ·) hCom.symm).trans (Category.assoc c l j).symm)
  have hFiber : a ≫ r = b ≫ r :=
    pullback.hom_ext
      ((hProj a).trans ((congrArg (· ≫ j) hAmbient).trans (hProj b).symm))
      ((Category.assoc a r s).trans (hResidue.trans (Category.assoc b r s).symm))
  exact pullback.hom_ext hAmbient hFiber

theorem physical_tau_to_original_tau_arm_unique
    (f : Spec (.of (tauClosedRing τ hτ)) ⟶ originalMarkedFirstFiberTauArm τ hτ)
    (hAmbient : f ≫ originalMarkedFirstFiberTauArmToAmbient τ hτ =
      physicalTauClosedToAmbient τ hτ)
    (hResidue : f ≫ nativeTauArmToResidue τ hτ = physicalTauClosedToResidue τ hτ) :
    f = physicalTauClosedToOriginalTauArm τ hτ :=
  original_tau_arm_map_ext τ hτ
    (hAmbient.trans (physical_tau_to_original_tau_arm_to_ambient τ hτ).symm)
    (hResidue.trans (physical_tau_to_original_tau_arm_to_residue τ hτ).symm)

variable [IsDomain R] (q : Fin 2 → R)

theorem physical_tau_original_same_mark_via_comparison :
    Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q)) ≫
        physicalTauClosedToOriginalTauArm τ hτ =
      markedSectionIntoOriginalFirstFiberTauArm τ hτ q := by
  let v := Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q))
  let c := physicalTauClosedToOriginalTauArm τ hτ
  let f := markedSectionIntoOriginalFirstFiberTauArm τ hτ q
  let pU := originalMarkedFirstFiberTauArmToAmbient τ hτ
  let pZ := originalMarkedFirstFiberTauArmToFiber τ hτ
  let pB := originalMarkedFirstFiberToResidue τ
  let p := nativeTauArmToResidue τ hτ
  have hL : (v ≫ c) ≫ pU = f ≫ pU :=
    (Category.assoc v c pU).trans
      ((congrArg (v ≫ ·) (physical_tau_to_original_tau_arm_to_ambient τ hτ)).trans
        (marked_section_tau_arm_to_ambient τ hτ q).symm)
  have hF : f ≫ p = 𝟙 (Spec (.of (R ⧸ Ideal.span ({τ} : Set R)))) :=
    (Category.assoc f pZ pB).symm.trans
      ((congrArg (· ≫ pB) (marked_section_tau_arm_to_first_fiber τ hτ q)).trans
        (marked_section_first_fiber_to_residue τ hτ q))
  have hR : (v ≫ c) ≫ p = f ≫ p :=
    (Category.assoc v c p).trans
      ((congrArg (v ≫ ·) (physical_tau_to_original_tau_arm_to_residue τ hτ)).trans
        ((original_physical_tau_mark_section τ hτ q).trans hF.symm))
  exact original_tau_arm_map_ext τ hτ hL hR

end
end BiranII.OriginalPhysicalToNativeTauArm
