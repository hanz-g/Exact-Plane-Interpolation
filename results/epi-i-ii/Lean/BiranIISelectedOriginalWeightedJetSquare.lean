import BiranIISelectedOriginalPlaneJetSite
import BiranIINativeWeightedLineKernel

/-! Genuine finite marked evaluation square in the same chosen k
and actual selected original E_i. The same single native homogeneous
source iso handles all original labels. The actual tuple of marked
closed adjunction units is the original atSites Hasse map, via the
actual fat-point target isomorphisms and original localJet. -/
namespace BiranII.SelectedOriginalWeightedJetSquare
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeActualPlaneHomogeneousSource BiranII.SelectedOriginalPlaneJetSite
open BiranII.OriginalTauFirstPlaneLabels BiranII.NativeWeightedLineKernel
open BiranII.NativeClosedLineDiagram BiranII
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIOneMarkedRees EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_selected_original_weighted_jet_square
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}} [E.Over (Spec (CommRingCat.of k))]
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)))
    {ι : Type v} (s : Finset ι) (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ) (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k) :
    let Q := (pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    let nn : s → ℕ := fun a => n a.val
    let pp : s → k × k := fun a => p a.val
    ∃ (eSource : Lower k (D+1) ≃ₗ[k] Γ(Q,⊤))
      (eTarget : (∀ a : s, Γ(nativePushPullLine (((m a.val).ker ^ n a.val).subschemeι) Q,⊤))
        ≃ₗ[k] Targets k nn),
      ∀ c : Lower k (D+1),
        eTarget (nativeGroundWeightedTupleEval k s (fun a => (m a).ker) n Q (eSource c)) =
          BiranII.atSites nn pp (D+1) c := by
  classical
  intro Q nn pp
  let a := w ≫ (tauFirstPlaneIso k).hom
  let _ : IsIso a := by dsimp only [a]; infer_instance
  have ha : a ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      CategoryTheory.over E (Spec (CommRingCat.of k)) := by
    change (w ≫ (tauFirstPlaneIso k).hom) ≫ Proj.toSpecCoeff (R := k) (planeGrading k) = _
    rw [Category.assoc,tau_first_plane_iso_over_ground,hGround]
  obtain ⟨eQ⟩ := actual_selected_original_tau_first_line_iso k D w
  let eM := nativeActualPlaneHomogeneousSource k D a ha Q eQ
  let eSource := (formsOfJetCoefficients D).trans eM
  have hSites (j : s) : ∃ e : Γ(nativePushPullLine (((m j.val).ker ^ n j.val).subschemeι) Q,⊤)
        ≃ₗ[k] (MvPolynomial (Fin 2) k ⧸ markedIdeal (pp j) ^ nn j),
      ∀ F : planeGrading k D,
        e ((nativePushPullLineUnit (((m j.val).ker ^ n j.val).subschemeι) Q).app ⊤ (eM F)) =
          Ideal.Quotient.mk (markedIdeal (pp j) ^ nn j)
            (TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val) := by
    let _ : IsClosedImmersion (m j.val) := hc j.val
    exact actual_selected_original_plane_jet_site k D w hGround (m j.val) (pp j) (nn j) (hm j.val) eQ
  choose eSite heSite using hSites
  let eValues := LinearEquiv.piCongrRight eSite
  let eTarget := eValues.trans (localJet nn pp)
  have hSquare (F : planeGrading k D) :
      eValues (nativeGroundWeightedTupleEval k s (fun a => (m a).ker) n Q (eM F)) =
        originalFatPointValues nn pp D F := by
    funext j
    exact (heSite j F).trans (originalFatPointValues_literal nn pp D F j).symm
  refine ⟨eSource,eTarget,?_⟩
  intro c
  change localJet nn pp (eValues (nativeGroundWeightedTupleEval k s (fun a => (m a).ker)
    n Q (eM (formsOfJetCoefficients D c)))) = _
  rw [hSquare]
  exact original_fat_point_jet_square nn pp D c

end
end BiranII.SelectedOriginalWeightedJetSquare
