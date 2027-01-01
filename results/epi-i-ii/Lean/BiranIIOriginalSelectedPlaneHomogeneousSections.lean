import BiranIINativeIsoGroundGlobalSections
import BiranIIOriginalLabelledPositiveTwisting
import EPIPaperICriticalOriginalProperAmbientH0FatPointJets

/-! Every section of the actual selected positive plane line is the
same homogeneous polynomial section transported along the actual
graded label rename and chosen w. The literal generator readback and
ground action are retained; no marked rank is asserted here. -/
namespace BiranII.OriginalSelectedPlaneHomogeneousSections
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeIsoGroundGlobalSections BiranII.OriginalLabelledProjectiveSpace
open BiranII.OriginalLabelledPositiveTwisting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

def actualOriginalFin3HomogeneousGroundSections (k : Type u) [Field k] (n : ℕ) :
    let X := Proj (planeGrading k)
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
    planeGrading k n ≃ₗ[k] Γ(Proj.twistingSheaf (planeGrading k) (n : ℤ),⊤) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let e := originalAmbientFormsEquiv k n
  refine { toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := ?_ }
  intro c F
  change Proj.toTwistingSheaf (planeGrading k) (rfl : (n : ℤ) = n) ⊤ (c • F) =
    c • Proj.toTwistingSheaf (planeGrading k) (rfl : (n : ℤ) = n) ⊤ F
  rw [base_smul_globalSections]
  exact (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (planeGrading k) rfl c F).symm

theorem actualOriginalFin3HomogeneousGroundSections_apply
    (k : Type u) [Field k] {n : ℕ} (F : planeGrading k n) :
    actualOriginalFin3HomogeneousGroundSections k n F =
      Proj.toTwistingSheaf (planeGrading k) (rfl : (n : ℤ) = n) ⊤ F := rfl

theorem actual_original_selected_plane_homogeneous_sections
    (k : Type u) [Field k] (n : ℕ) {E : Scheme.{u}}
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (rE : E ⟶ Spec (CommRingCat.of k))
    (hGround : w ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = rE) :
    let PP := Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
    let P₃ := Proj (planeGrading k)
    let L := Proj.twistingSheaf (planeGrading k) (n : ℤ)
    let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)
    let Q := (pullback w).obj T
    let _ : PP.Over (Spec (CommRingCat.of k)) :=
      ⟨Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)⟩
    let _ : P₃.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
    let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rE⟩
    let eR := originalPlaneOrdinaryProjectiveIso k
    ∃ (eT : (pullback eR.hom).obj L ≅ T) (e : planeGrading k n ≃ₗ[k] Γ(Q,⊤)),
      ∀ F : planeGrading k n, e F =
        ((pullbackPushforwardAdjunction w).unit.app T).app ⊤
          (eT.hom.app ⊤ (((pullbackPushforwardAdjunction eR.hom).unit.app L).app ⊤
            (Proj.toTwistingSheaf (planeGrading k) (rfl : (n : ℤ) = n) ⊤ F))) := by
  intro PP P₃ L T Q overPP overP₃ overE eR
  let _ : PP.Over (Spec (CommRingCat.of k)) := overPP
  let _ : P₃.Over (Spec (CommRingCat.of k)) := overP₃
  let _ : E.Over (Spec (CommRingCat.of k)) := overE
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) :=
    ⟨labelled_projective_iso_over_ground k originalPlaneLabelEquiv⟩
  let _ : w.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  obtain ⟨eT⟩ := actual_original_labelled_positive_twisting_rename k n
  let e₁ := nativeActualIsoPullbackGroundSections k eR L
  let e₂ := nativeActualModuleIsoGroundSections k eT
  let e₃ := nativeActualIsoPullbackGroundSections k (asIso w) T
  let e := (actualOriginalFin3HomogeneousGroundSections k n).trans (e₁.trans (e₂.trans e₃))
  refine ⟨eT,e,?_⟩
  intro F
  change e₃ (e₂ (e₁ (actualOriginalFin3HomogeneousGroundSections k n F))) = _
  have h₁ (s : Γ(L,⊤)) : e₁ s =
      ((pullbackPushforwardAdjunction eR.hom).unit.app L).app ⊤ s := rfl
  have h₂ (s : Γ((pullback eR.hom).obj L,⊤)) : e₂ s = eT.hom.app ⊤ s := rfl
  have h₃ (s : Γ(T,⊤)) : e₃ s =
      ((pullbackPushforwardAdjunction w).unit.app T).app ⊤ s := rfl
  rw [h₃,h₂,h₁,actualOriginalFin3HomogeneousGroundSections_apply]

end
end BiranII.OriginalSelectedPlaneHomogeneousSections
