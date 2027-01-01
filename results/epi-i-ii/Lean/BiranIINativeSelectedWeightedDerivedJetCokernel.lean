import BiranIINativeWeightedSelectedDerivedCokernel
import BiranIINativeGroundWeightedLineCokernel
import BiranIISelectedOriginalWeightedJetDefects

/-! γ is now actual derived H¹ of the specified selected blowup line, not
a surrogate dimension. The same intrinsic marked plane and the actual
mark equalities in the canonical tau-first chart give its exact ordered
Hasse jet cokernel, in degree D (cutoff D+1). -/
namespace BiranII.NativeSelectedWeightedDerivedJetCokernel
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.NativeWeightedSelectedDerivedCokernel
open BiranII.NativeGroundWeightedLineCokernel BiranII.SelectedOriginalWeightedJetDefects
open BiranII.OriginalTauFirstPlaneLabels BiranII
open EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPILinearEquivCokernelOfSquare
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_selected_weighted_derived_jet_cokernel
    (k : Type u) [Field k] (D : ℕ) {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (rE : E ⟶ Spec (CommRingCat.of k))
    (pB : B ⟶ E) (M : B.Modules)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = rE)
    {ι : Type v} (s : Finset ι) (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ) (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (I : E.IdealSheafData)
    (hGeom : NativeWeightedSelectedGeometry rB rE pB M
      ((Scheme.Modules.pullback w).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ)))
      I s (fun a => (m a).ker) n) :
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Nonempty (Cohomology M 1 ≃ₗ[k] ((BiranII.Targets k (fun a : s => n a.val)) ⧸ LinearMap.range
        (BiranII.atSites (fun a : s => n a.val) (fun a : s => p a.val) (D+1)))) := by
  intro bOver
  let _ : B.Over (Spec (CommRingCat.of k)) := bOver
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨rE⟩
  let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf
    (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
  obtain ⟨eClosed⟩ := actual_native_weighted_selected_derived_HOne_closed_evaluation_cokernel
    rB rE pB M Q I s (fun a => (m a).ker) n hGeom
  obtain ⟨eTuple⟩ := actual_native_ground_weighted_line_cokernel
    k s (fun a => (m a).ker) n I hGeom.idealProduct hGeom.marksDisjoint Q hGeom.planeFrames
  obtain ⟨_,⟨eJets⟩⟩ := actual_selected_original_weighted_jet_defects k D w hGround s m p n hc hm
  exact ⟨eClosed.trans (eTuple.trans eJets)⟩

end
end BiranII.NativeSelectedWeightedDerivedJetCokernel
