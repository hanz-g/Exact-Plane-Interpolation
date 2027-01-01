import BiranIINativeClosedEvaluationModuleIso
import BiranIISelectedOriginalWeightedJetDefects
import BiranIINativeGroundWeightedLineCokernel

/-! On the original actual Fin3 plane, its signed twist in nonnegative
degree has exactly the native closed evaluation cokernel of the literal
ordered polynomial Hasse jets. The same marked m and tau-first label
are kept; the module iso uses the actual positive twisting rename. -/
namespace BiranII.NativeFin3WeightedJetCokernel
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalTauFirstPlaneLabels BiranII.SelectedOriginalPlaneJetSite
open BiranII.SelectedOriginalWeightedJetDefects BiranII.NativeGroundWeightedLineCokernel
open BiranII.NativeClosedEvaluationModuleIso BiranII.NativeClosedLineDiagram
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_fin3_to_tau_first_pulled_twist_iso
    (k : Type u) [Field k] (D : ℕ) :
    Nonempty (Proj.twistingSheaf (planeGrading k) (D : ℤ) ≅
      (Scheme.Modules.pullback (tauFirstPlaneIso k).inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))) := by
  let P := Proj (planeGrading k)
  let L := Proj.twistingSheaf (planeGrading k) (D : ℤ)
  let w := (tauFirstPlaneIso k).inv
  have ha : w ≫ (tauFirstPlaneIso k).hom = 𝟙 P := (tauFirstPlaneIso k).inv_hom_id
  obtain ⟨eQ⟩ := actual_selected_original_tau_first_line_iso k D w
  have hObj : ((Scheme.Modules.pullback (𝟙 P)).obj L) =
      ((Scheme.Modules.pullback (w ≫ (tauFirstPlaneIso k).hom)).obj L) :=
    congrArg (fun f : P ⟶ P => (Scheme.Modules.pullback f).obj L) ha.symm
  exact ⟨((Scheme.Modules.pullbackId P).app L).symm ≪≫ eqToIso hObj ≪≫ eQ⟩

theorem actual_native_fin3_weighted_jet_cokernel
    (k : Type u) [Field k] (D : ℕ) {ι : Type v} (s : Finset ι)
    (m : ι → (Spec (CommRingCat.of k) ⟶ Proj (planeGrading k)))
    (p : ι → k × k) (n : ι → ℕ)
    (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥(Proj (planeGrading k)))
      (((m b).ker).support : Set ↥(Proj (planeGrading k))))) :
    let P := Proj (planeGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (planeGrading k)⟩
    let L := Proj.twistingSheaf (planeGrading k) (D : ℤ)
    let K : P.IdealSheafData := ∏ a ∈ s, (m a).ker ^ n a
    let f := nativeActualGroundSectionsMap k (nativePushPullLineUnit K.subschemeι L)
    Nonempty ((Γ(nativePushPullLine K.subschemeι L,⊤) ⧸ LinearMap.range f) ≃ₗ[k]
      ((BiranII.Targets k (fun a : s => n a.val)) ⧸
        LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => p a.val) (D+1)))) := by
  intro P overP L K f
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let H := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let w := (tauFirstPlaneIso k).inv
  let _ : IsIso w := by dsimp only [w]; infer_instance
  have ha : w ≫ (tauFirstPlaneIso k).hom = 𝟙 P := (tauFirstPlaneIso k).inv_hom_id
  have hGround : w ≫ Proj.toSpecCoeff (R := k) H =
      CategoryTheory.over P (Spec (CommRingCat.of k)) := by
    change (tauFirstPlaneIso k).inv ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      Proj.toSpecCoeff (R := k) (planeGrading k)
    rw [← tau_first_plane_iso_over_ground k,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  have hm' (a : ι) : m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k := by
    rw [ha,Category.comp_id]
    exact hm a
  let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf H (D : ℤ))
  obtain ⟨eL⟩ := actual_native_fin3_to_tau_first_pulled_twist_iso k D
  let e : L ≅ Q := eL
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ H 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hCov : (⨆ j, Proj.basicOpen H (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top H xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames (Proj.twistingSheaf H (D : ℤ)) :=
    proj_hasNativeCofinalFrames xs hxs hCov (D : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w _ hT
  obtain ⟨_hKer,_hRange,⟨eMQ⟩⟩ := actual_native_closed_evaluation_module_iso_defects k K e
  obtain ⟨eCRT⟩ := actual_native_ground_weighted_line_cokernel k s (fun a => (m a).ker) n K rfl hd Q hQ
  obtain ⟨_hJetKer,⟨eJet⟩⟩ := actual_selected_original_weighted_jet_defects k D w hGround s m p n hc hm'
  exact ⟨eMQ.trans (eCRT.trans eJet)⟩

end
end BiranII.NativeFin3WeightedJetCokernel
