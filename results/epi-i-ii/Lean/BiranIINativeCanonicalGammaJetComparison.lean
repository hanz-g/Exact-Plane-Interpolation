import BiranIINativeSelectedWeightedDerivedJetCokernel

/-! The derived H¹ and the marked jet cokernel over the same chosen field k. -/
namespace BiranII.NativeCanonicalGammaJetComparison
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

open BiranII.NativeSelectedWeightedDerivedJetCokernel

set_option linter.dupNamespace false in
def NativeCanonicalGammaJetComparison (k : Type u) [Field k] {B : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of k)) (M : B.Modules)
    {ι : Type v} (s : Finset ι) (p : ι → k × k) (n : ι → ℕ) (D : ℕ) : Prop :=
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Nonempty (Cohomology M 1 ≃ₗ[k] ((BiranII.Targets k (fun a : s => n a.val)) ⧸ LinearMap.range
        (BiranII.atSites (fun a : s => n a.val) (fun a : s => p a.val) (D+1))))

theorem actual_native_canonical_gamma_jet_comparison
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
    NativeCanonicalGammaJetComparison k rB M s p n D :=
  actual_native_selected_weighted_derived_jet_cokernel k D rB rE pB M w hGround s m p n hc hm I hGeom
end
end BiranII.NativeCanonicalGammaJetComparison
