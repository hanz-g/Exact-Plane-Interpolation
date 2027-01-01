import BiranIISelectedOriginalWeightedJetDefects
import BiranIINativePolynomialProjectiveNegativeSections

namespace BiranII.NativeSelectedBetaJetKernel
open CategoryTheory AlgebraicGeometry Scheme.Modules
open BiranII.NativeWeightedLineKernel BiranII.SelectedOriginalWeightedJetDefects
open BiranII.NativePolynomialProjectiveNegativeSections BiranII.NativeIsoGroundGlobalSections
open BiranII.OriginalTauFirstPlaneLabels BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_selected_beta_jet_kernel
    (k : Type u) [Field k] {X E : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [E.Over (Spec (CommRingCat.of k))]
    (p : X ⟶ E)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    (H : X.IdealSheafData) {ι : Type v} (s : Finset ι)
    (m : ι → (Spec (CommRingCat.of k) ⟶ E)) (coords : ι → k × k) (n : ι → ℕ)
    (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (coords a)))) ≫ xZeroParameterization k)
    (ki : ℕ) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) ((ki : ℤ)-1))
    let L := siteTensor ((pullback p).obj Q) H.sheaf
    Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker
      (nativeGroundWeightedTupleEval k s (fun a => (m a).ker) n Q)) →
    (0 < ki → Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) ki))) ∧
    (ki = 0 → Subsingleton Γ(L,⊤)) := by
  intro Q L hBeta
  obtain ⟨eBeta⟩ := hBeta
  constructor
  · intro hk
    let d := ki-1
    have hD : (d : ℤ) = (ki : ℤ)-1 := by dsimp only [d]; omega
    have hD' : d+1 = ki := Nat.sub_add_cancel (Nat.succ_le_of_lt hk)
    obtain ⟨⟨eJet⟩,_⟩ := actual_selected_original_weighted_jet_defects k d w hGround s m coords n hc hm
    change LinearMap.ker (nativeGroundWeightedTupleEval k s (fun a => (m a).ker) n
      ((pullback w).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (d : ℤ)))) ≃ₗ[k]
      LinearMap.ker (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)) at eJet
    rw [hD,hD'] at eJet
    exact ⟨eBeta.trans eJet⟩
  · intro hk
    let G := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let P := Proj G
    let T := Proj.twistingSheaf G ((ki : ℤ)-1)
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) G⟩
    let eW : E ≅ P := asIso w
    let _ : eW.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
    let eQ := nativeActualIsoPullbackGroundSections k eW T
    have hT : ∀ z : Γ(T,⊤), z = 0 := fun z =>
      actual_native_polynomial_projective_negative_sections k ((ki : ℤ)-1) (by omega) z
    have hQ : ∀ z : Γ(Q,⊤), z = 0 := by
      intro z
      obtain ⟨x,rfl⟩ := eQ.surjective z
      rw [hT x,map_zero]
    let _ : Subsingleton Γ(Q,⊤) := ⟨fun x y => (hQ x).trans (hQ y).symm⟩
    exact ⟨fun x y => eBeta.injective (Subsingleton.elim _ _)⟩
end
end BiranII.NativeSelectedBetaJetKernel
