import BiranIIActualOriginalGeometricMatchingAt
import BiranIIActualOriginalProjectiveAttachingGlue

/-! For the actual projective gluing produced from the original old
and inner canonical attaching charts, the literal native pullback
identification on restricted sections is exactly the canonical
binary action already used in the fixed simultaneous matching.
This bridges the true geometric M_phi to the attained projective
matrix open without replacing phi or its line identification. -/
namespace BiranII.NativeOriginalGeometricProjectiveMatching
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open NativeIsoGroundGlobalSections NativePullbackTraceSectionsIso
open NativeAttachingTopLayerComparison NativeRetainedBinaryFormEquiv
open NativeAttachingBinaryProjectiveGroundSections
open NativeOriginalGeometricMatchingAt NativeOriginalProjectiveAttachingGlue
open NativeRetainedBinaryProjectiveAutomorphism NativeRetainedProjectiveTwistAction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_original_geometric_projective_matching
    (k : Type u) [Field k] [Infinite k] {X₀ R B : Scheme.{u}}
    [X₀.Over (Spec (CommRingCat.of k))] [R.Over (Spec (CommRingCat.of k))]
    [B.Over (Spec (CommRingCat.of k))]
    (j : R ⟶ X₀) [j.IsOver (Spec (CommRingCat.of k))] (M₀ : X₀.Modules)
    (D : B.IdealSheafData) (L : B.Modules) (d : ℕ)
    (w₀ : R ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (eR : D.subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hW : w₀.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = (R ↘ Spec (CommRingCat.of k)))
    (hR : eR.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
      D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k)))
    (e₀ : (pullback j).obj M₀ ≅ (pullback w₀.hom).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)))
    (eTrace : (pullback D.subschemeι).obj L ≅ (pullback eR.hom).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)))
    (g : (k × k) ≃ₗ[k] (k × k)) :
    let γ := actualRetainedProjectiveLinearIso k g
    let φ := (eR ≪≫ γ) ≪≫ w₀.symm
    let c := nativeOriginalOldBinaryCoefficientIso k j M₀ d w₀ hW e₀
    let eS := (nativeAttachingPulledLineCoefficientIso k (B ↘ Spec (CommRingCat.of k))
      D L d eR hR eTrace).trans (nativeRetainedBinaryFormEquiv k d).symm
    ∃ (hφ : φ.hom ≫ (R ↘ Spec (CommRingCat.of k)) = D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k)))
      (eφ : (pullback φ.hom).obj ((pullback j).obj M₀) ≅ (pullback D.subschemeι).obj L),
      ∀ s : Γ(nativePushPullLine j M₀,⊤),
        eS (nativeActualOriginalAttachingGlueIso k j M₀ D L φ hφ eφ s) =
          actualRetainedProjectiveBinaryAction k g d (c s) := by
  intro γ φ c eS
  let _ : (Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)).Over
      (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k)
        (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)⟩
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k))⟩
  let _ : D.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : w₀.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hW⟩
  let _ : eR.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR⟩
  let _ : γ.hom.IsOver (Spec (CommRingCat.of k)) := ⟨actual_retained_projective_linear_iso_ground k g⟩
  obtain ⟨hφ,eφ,hValue⟩ :=
    actual_native_original_projective_attaching_glue k
      (R ↘ Spec (CommRingCat.of k)) (D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k)))
      w₀ eR hW hR d e₀ eTrace g
  let _ : φ.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hφ⟩
  let A₀ := (pullback j).obj M₀
  let AI := (pullback D.subschemeι).obj L
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)
  let U₀ := nativeActualPushforwardGlobalSectionsEquiv k j A₀
  let UI := nativeActualPushforwardGlobalSectionsEquiv k D.subschemeι AI
  let F₀ := nativePullbackTraceSectionsIso k w₀ T e₀
  let FI := nativePullbackTraceSectionsIso k eR T eTrace
  let E := (nativeRetainedBinaryFormEquiv k d).trans (actualNativeAttachingHomogeneousGroundSections k d)
  let A := actualRetainedProjectiveGroundTwistAction k g d
  let eG := nativeActualOriginalAttachingGlueIso k j M₀ D L φ hφ eφ
  let eγ := actualRetainedProjectiveTwistIso k g d
  refine ⟨hφ,eφ,?_⟩
  intro s
  let t : Γ(T,⊤) := F₀ (U₀ s)
  have hOld : e₀.hom.app ⊤ (U₀ s) = actualNativePullSection w₀.hom T ⊤ t :=
    (actual_native_pullback_trace_sections_iso_readback k w₀ T e₀ (U₀ s) t).mp rfl
  have hIn : UI (eG s) = eφ.hom.app ⊤ (actualNativePullSection φ.hom A₀ ⊤ (U₀ s)) := by
    let u := nativeActualIsoPullbackGroundSections k φ A₀
    let v := nativeActualModuleIsoGroundSections k eφ
    change UI (UI.symm (v (u (U₀ s)))) = _
    rw [UI.apply_symm_apply,actual_native_module_iso_ground_sections_apply,
      actual_native_iso_pullback_ground_sections_apply]
  have hAct : A t = eγ.hom.app ⊤ (actualNativePullSection γ.hom T ⊤ t) := by
    let u := nativeActualIsoPullbackGroundSections k γ T
    let v := nativeActualModuleIsoGroundSections k eγ
    change v (u t) = _
    rw [actual_native_module_iso_ground_sections_apply,actual_native_iso_pullback_ground_sections_apply]
  have hRead : FI (UI (eG s)) = A t := by
    apply (actual_native_pullback_trace_sections_iso_readback k eR T eTrace (UI (eG s)) (A t)).mpr
    rw [hIn,hAct]
    exact hValue (U₀ s) t hOld
  have hc : c s = E.symm t := rfl
  calc
    _ = E.symm (FI (UI (eG s))) := rfl
    _ = E.symm (A t) := congrArg E.symm hRead
    _ = _ := by
      rw [hc]
      change E.symm (A t) = E.symm (A (E (E.symm t)))
      rw [E.apply_symm_apply]

end
end BiranII.NativeOriginalGeometricProjectiveMatching
