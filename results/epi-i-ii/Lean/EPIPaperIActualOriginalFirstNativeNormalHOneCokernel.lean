import EPIPaperIActualOriginalFirstNativeWeightedGeometry
import EPIPaperIActualSelectedMarkedNormalHOneCokernelLiteral

/-! The literal old original ten-point surface, not an abstract selected
component: the full actual native normal obstruction cokernel of its
weighted line, and the exact ordered Hasse jet generator readback.
The original characteristic-zero roster is separated by its already
proved injectivity. In particular hGeom is not a hypothesis. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.FirstNormalNativeWeight
open EPI.ActualSiteTensorSection
open BiranII.NativeWeightedSelectedGeometryCertificate BiranII.OriginalTauFirstPlaneLabels BiranII
open EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u

theorem actual_original_first_native_normal_HOne_cokernel
    (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K) (a : Div) :
    let p := down (specialList e)
    let Q := (Scheme.Modules.pullback (tauFirstPlaneIso K).inv).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) (a.1.toNat : ℤ))
    let H := ExceptionalWeight.weight (specialList e) (ordersOf a)
    let M := siteTensor ((Scheme.Modules.pullback p).obj Q) H.sheaf
    let v := site (point e)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let f := BiranII.atSites (ordersOf a) v (a.1.toNat + 1)
    let g := (matrix v a).mulVecLin
    ∃ (eJ : Cohomology M 1 ≃ₗ[K]
           (BiranII.Targets K (ordersOf a) ⧸ LinearMap.range f))
      (eN : Cohomology M 1 ≃ₗ[K] Coker v a),
      eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v a) ∧
      (∀ z : BiranII.Targets K (ordersOf a), eN (eJ.symm ((LinearMap.range f).mkQ z)) =
        (LinearMap.range g).mkQ (packTarget K (ordersOf a) z)) ∧
      (∀ u₀ : LocalData K, eN (eJ.symm ((LinearMap.range f).mkQ
        ((packTarget K (ordersOf a)).symm (localJets v a u₀)))) = obstruction v a u₀) := by
  intro p Q H M v
  have hSep : Separated (specialList e) := by
    intro i j hij
    have hn : specialList e i ≠ specialList e j := by
      intro h
      exact hij (sites_injective e (Prod.ext (congrFun h 0) (congrFun h 1)))
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
    exact ⟨b,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.symm)⟩
  let w := (tauFirstPlaneIso K).inv
  let _ : IsIso w := inferInstanceAs (IsIso (tauFirstPlaneIso K).inv)
  let m (i : Ten) := markedPoint (specialList e i)
  let I := originalFirstBaseWeight (specialList e) (ordersOf a)
  have hGround : w ≫ Proj.toSpecCoeff (R := K)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) K) = ProjectiveMarks.base K :=
    (actual_original_first_native_tau_plane_mark_readback K (v 0)).1
  have hc (i : Ten) : IsClosedImmersion (m i) := ProjectiveMarks.closed_point (specialList e i)
  have hm (i : Ten) : m i ≫ (w ≫ (tauFirstPlaneIso K).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (v i)))) ≫
        xZeroParameterization K :=
    (actual_original_first_native_tau_plane_mark_readback K (v i)).2
  have hGeom : NativeWeightedSelectedGeometry (family (specialList e)) (ProjectiveMarks.base K)
      p M Q I (Finset.univ : Finset Ten) (fun i => (m i).ker) (ordersOf a) :=
    actual_original_first_native_weighted_geometry K (specialList e) hSep a.1.toNat (ordersOf a)
  exact literal_actual_selected_marked_normal_HOne_cokernel K a (family (specialList e))
    (ProjectiveMarks.base K) p M w hGround m v hc hm I hGeom

end
end EPI.Incidence.Coble.Normal
