import BiranIIOriginalPhysicalTauCartesian
import BiranIIOriginalPhysicalToNativeTauArm

/-! Compare the original physical closed τ chart to the same native central τ arm, by canceling
the actual bottom pullback. The forward map is the given one, and the inverse preserves its
mark. -/
namespace BiranII.OriginalPhysicalNativeTauArmIso

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalMarkedTrueCentralArm
open BiranII.OriginalPhysicalTauCartesian BiranII.OriginalPhysicalToNativeTauArm

set_option autoImplicit false

noncomputable section
universe u
variable {R : Type u} [CommRing R] (τ : R) (hτ : τ ≠ 0)

theorem original_physical_tau_native_arm_isPullback :
    IsPullback (physicalTauClosedToAmbient τ hτ)
      (physicalTauClosedToOriginalFirstFiber τ hτ)
      (firstDNCActualTauChartι τ hτ) (originalMarkedFirstFiberToProj τ) := by
  let a := physicalTauClosedToAmbient τ hτ
  let f := physicalTauClosedToOriginalFirstFiber τ hτ
  let b := physicalTauClosedToResidue τ hτ
  let j := firstDNCActualTauChartι τ hτ
  let z := originalMarkedFirstFiberToProj τ
  let p := firstDNCFirstBlowupToParameterSpec τ
  let s := originalMarkedFirstFiberToResidue τ
  let ρ := originalParameterSpecialization τ
  have hResidue : f ≫ s = b := pullback.lift_snd _ _ _
  have hAmbient : a ≫ j = f ≫ z := (pullback.lift_fst _ _ _).symm
  have hOuter : IsPullback a (f ≫ s) (j ≫ p) ρ :=
    (congrArg
      (fun k : Spec (.of (tauClosedRing τ hτ)) ⟶ Spec (.of (R ⧸ Ideal.span ({τ} : Set R))) =>
        IsPullback a k (j ≫ p) ρ) hResidue).mpr
      (original_physical_tau_parameter_isPullback τ hτ)
  have hBottom : IsPullback z s p ρ := IsPullback.of_hasPullback p ρ
  exact hOuter.of_bot hAmbient hBottom

def originalPhysicalTauIsoNativeArm :
    Spec (.of (tauClosedRing τ hτ)) ≅ originalMarkedFirstFiberTauArm τ hτ :=
  (original_physical_tau_native_arm_isPullback τ hτ).isoPullback

theorem original_physical_tau_iso_hom_is_forward :
    (originalPhysicalTauIsoNativeArm τ hτ).hom = physicalTauClosedToOriginalTauArm τ hτ := by
  let h := original_physical_tau_native_arm_isPullback τ hτ
  exact pullback.hom_ext
    (h.isoPullback_hom_fst.trans (physical_tau_to_original_tau_arm_to_ambient τ hτ).symm)
    (h.isoPullback_hom_snd.trans (physical_tau_to_original_tau_arm_to_fiber τ hτ).symm)

theorem original_native_tau_inverse_to_ambient :
    (originalPhysicalTauIsoNativeArm τ hτ).inv ≫ physicalTauClosedToAmbient τ hτ =
      originalMarkedFirstFiberTauArmToAmbient τ hτ := by
  let e := originalPhysicalTauIsoNativeArm τ hτ
  let a := physicalTauClosedToAmbient τ hτ
  let p := originalMarkedFirstFiberTauArmToAmbient τ hτ
  have hp : e.hom ≫ p = a :=
    (congrArg (· ≫ p) (original_physical_tau_iso_hom_is_forward τ hτ)).trans
      (physical_tau_to_original_tau_arm_to_ambient τ hτ)
  calc
    e.inv ≫ a = e.inv ≫ (e.hom ≫ p) := congrArg (e.inv ≫ ·) hp.symm
    _ = (e.inv ≫ e.hom) ≫ p := (Category.assoc e.inv e.hom p).symm
    _ = p := (congrArg (· ≫ p) e.inv_hom_id).trans (Category.id_comp p)

theorem original_native_tau_inverse_to_residue :
    (originalPhysicalTauIsoNativeArm τ hτ).inv ≫ physicalTauClosedToResidue τ hτ =
      nativeTauArmToResidue τ hτ := by
  let e := originalPhysicalTauIsoNativeArm τ hτ
  let b := physicalTauClosedToResidue τ hτ
  let p := nativeTauArmToResidue τ hτ
  have hp : e.hom ≫ p = b :=
    (congrArg (· ≫ p) (original_physical_tau_iso_hom_is_forward τ hτ)).trans
      (physical_tau_to_original_tau_arm_to_residue τ hτ)
  calc
    e.inv ≫ b = e.inv ≫ (e.hom ≫ p) := congrArg (e.inv ≫ ·) hp.symm
    _ = (e.inv ≫ e.hom) ≫ p := (Category.assoc e.inv e.hom p).symm
    _ = p := (congrArg (· ≫ p) e.inv_hom_id).trans (Category.id_comp p)

variable [IsDomain R] (q : Fin 2 → R)

theorem original_native_tau_inverse_preserves_same_mark :
    markedSectionIntoOriginalFirstFiberTauArm τ hτ q ≫
        (originalPhysicalTauIsoNativeArm τ hτ).inv =
      Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q)) := by
  let e := originalPhysicalTauIsoNativeArm τ hτ
  let f := markedSectionIntoOriginalFirstFiberTauArm τ hτ q
  let a := Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q))
  have hMark : a ≫ e.hom = f :=
    (congrArg (a ≫ ·) (original_physical_tau_iso_hom_is_forward τ hτ)).trans
      (physical_tau_original_same_mark_via_comparison τ hτ q)
  calc
    f ≫ e.inv = (a ≫ e.hom) ≫ e.inv := congrArg (· ≫ e.inv) hMark.symm
    _ = a ≫ (e.hom ≫ e.inv) := Category.assoc a e.hom e.inv
    _ = a := (congrArg (a ≫ ·) e.hom_inv_id).trans (Category.comp_id a)

end
end BiranII.OriginalPhysicalNativeTauArmIso
