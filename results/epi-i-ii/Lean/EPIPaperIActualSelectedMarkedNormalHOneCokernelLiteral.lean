import EPIPaperIActualSelectedMarkedNormalHOneCokernel

/-! Independent literal of the same actual geometric hypotheses, actual
   full ordered roster, and exact weighted cohomological quotient.
   The raw matrix uses the original universal Hasse jet matrix. -/
namespace EPI.Incidence.Coble.Normal
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.NativeSelectedWeightedDerivedJetCokernel
open BiranII.FullRosterJetCokernel BiranII.OriginalTauFirstPlaneLabels BiranII
open EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem literal_actual_selected_marked_normal_HOne_cokernel
    (K : Type u) [Field K] (a : ℤ × (Fin 10 → ℤ)) {B E : Scheme.{u}}
    (rB : B ⟶ Spec (CommRingCat.of K)) (rE : E ⟶ Spec (CommRingCat.of K))
    (pB : B ⟶ E) (M : B.Modules)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := K)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) = rE)
    (m : Fin 10 → (Spec (CommRingCat.of K) ⟶ E)) (v : Fin 10 → K × K)
    (hc : ∀ i, IsClosedImmersion (m i))
    (hm : ∀ i, m i ≫ (w ≫ (tauFirstPlaneIso K).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (v i)))) ≫
        xZeroParameterization K)
    (I : E.IdealSheafData)
    (hGeom : NativeWeightedSelectedGeometry rB rE pB M
      ((Scheme.Modules.pullback w).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) (a.1.toNat : ℤ)))
      I (Finset.univ : Finset (Fin 10)) (fun i => (m i).ker) (fun i => (a.2 i).toNat)) :
    let _ : B.Over (Spec (CommRingCat.of K)) := ⟨rB⟩
    let n : Fin 10 → ℕ := fun i => (a.2 i).toNat
    let d := a.1.toNat + 1
    let f := BiranII.atSites n v d
    let g := ((universalMatrix ℤ n d).map (specialize v)).mulVecLin
    ∃ (eJ : Cohomology M 1 ≃ₗ[K]
          (BiranII.Targets K n ⧸ LinearMap.range f))
      (eN : Cohomology M 1 ≃ₗ[K] ((Row n → K) ⧸ LinearMap.range g)),
      eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v a) ∧
      (∀ z : BiranII.Targets K n, eN (eJ.symm ((LinearMap.range f).mkQ z)) =
        (LinearMap.range g).mkQ (packTarget K n z)) ∧
      (∀ u₀ : LocalData K, eN (eJ.symm ((LinearMap.range f).mkQ
        ((packTarget K n).symm (localJets v a u₀)))) = obstruction v a u₀) := by
  intro bOver
  let _ : B.Over (Spec (CommRingCat.of K)) := bOver
  dsimp only
  obtain ⟨eJ,eN,hE,hU⟩ := actual_selected_marked_normal_HOne_cokernel K a
    rB rE pB M w hGround m v hc hm I hGeom
  refine ⟨eJ,eN,hE,?_,hU⟩
  intro z
  let y : BiranII.Targets K (ordersOf a) ⧸ LinearMap.range
      (BiranII.atSites (ordersOf a) v (a.1.toNat + 1)) :=
    (LinearMap.range (BiranII.atSites (ordersOf a) v (a.1.toNat + 1))).mkQ z
  let eP := actualNormalPackedJetCokernelEquiv K v a
  have h₀ : eN (eJ.symm y) = (eJ.trans eP) (eJ.symm y) :=
    congrArg (fun e : Cohomology M 1 ≃ₗ[K] Coker v a => e (eJ.symm y)) hE
  have h₁ : (eJ.trans eP) (eJ.symm y) = eP (eJ (eJ.symm y)) :=
    LinearEquiv.trans_apply (e₁₂ := eJ) (e₂₃ := eP) (eJ.symm y)
  have h₂ : eP (eJ (eJ.symm y)) = eP y :=
    congrArg (fun q => eP q) (eJ.apply_symm_apply y)
  have h₃ : eP y = (LinearMap.range (matrix v a).mulVecLin).mkQ
      (packTarget K (ordersOf a) z) :=
    actual_normal_packed_jet_cokernel_generator K v a z
  change eN (eJ.symm y) = (LinearMap.range (matrix v a).mulVecLin).mkQ
    (packTarget K (ordersOf a) z)
  exact h₀.trans (h₁.trans (h₂.trans h₃))

end
end EPI.Incidence.Coble.Normal
