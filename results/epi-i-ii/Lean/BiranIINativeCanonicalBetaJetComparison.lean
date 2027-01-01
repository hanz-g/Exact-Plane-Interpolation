import BiranIINativeSelectedWeightedBothDegreeGround
import BiranIINativeSelectedBetaJetKernel

namespace BiranII.NativeCanonicalBetaJetComparison
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection
open BiranII.NativeSelectedWeightedBothDegreeGround BiranII.NativeSelectedBetaJetKernel
open BiranII.SelectedOriginalWeightedJetDefects BiranII.OriginalTauFirstPlaneLabels
open BiranII EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

/-! Exact signed lower/upper native jet kernels, on the already chosen
plane morphism and fat-mark roster. The additional actual arrow identity
is carried as the last conjunct, so the original witness is unchanged. -/
def CanonicalBetaJetComparison
    (k : Type u) [Field k] {X E : Scheme.{u}}
    (rB : X ⟶ Spec (CommRingCat.of k))
    (p : X ⟶ E) (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (H : X.IdealSheafData) (L : X.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop) : Prop :=
    let Qminus := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) ((d : ℤ)-1))
    let Lminus := siteTensor ((pullback p).obj Qminus) H.sheaf
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    (0 < d → Nonempty (Γ(Lminus,⊤) ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) d))) ∧
    (d = 0 → Subsingleton Γ(Lminus,⊤)) ∧
    Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))) ∧
    Nonempty (L ≅ siteTensor ((pullback p).obj
      ((pullback w).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (d : ℤ)))) H.sheaf) ∧ P

theorem actual_native_canonical_beta_jet_comparison
    (k : Type u) [Field k] {X E : Scheme.{u}}
    (rB : X ⟶ Spec (CommRingCat.of k))
    (p : X ⟶ E) (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (H : X.IdealSheafData) (L : X.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (rS : E ⟶ Spec (CommRingCat.of k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = rS)
    (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (coords a)))) ≫ xZeroParameterization k)
    (hBeta : BothDegreeGroundComparison k rS rB p w H L s (fun a => (m a).ker) n d)
    (hP : P) :
    CanonicalBetaJetComparison k rB p w H L s coords n d P := by
  unfold CanonicalBetaJetComparison
  intro Qminus Lminus overB
  let _ : X.Over (Spec (CommRingCat.of k)) := overB
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rS⟩
  unfold BothDegreeGroundComparison at hBeta
  have hNeg := actual_native_selected_beta_jet_kernel k p w hGround H s m coords n hc hm d hBeta.2.1
  obtain ⟨ePos⟩ := hBeta.2.2
  obtain ⟨⟨eKer⟩,_⟩ := actual_selected_original_weighted_jet_defects k d w hGround s m coords n hc hm
  exact ⟨hNeg.1,hNeg.2,⟨ePos.trans eKer⟩,hBeta.1,hP⟩

end
end BiranII.NativeCanonicalBetaJetComparison
