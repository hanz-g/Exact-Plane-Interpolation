import BiranIIOriginalClusterSimultaneousNativeHZero
import BiranIIOriginalNativeIndividualTestsOutput
import BiranIIOriginalIntrinsicChartData

/-! Paper II, Corollary 10.3, second assertion. Both sides are section
dimensions on the actual marked blowups. The same charts and the same
ordinary marking work for all degrees, before imposing any nef tests. -/
namespace BiranII.NativeEvenUpper
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalFirstSmooth
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z v
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem

open BiranII.OriginalClusterSignedTwoStagePlaneSystem
open BiranII.OriginalClusterOrderAtSigned Classical


open BiranII.OriginalClusterModifiedTotalLineHZero
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPI.Leading EPI.Collision EPI.Matching EPI.Plane EPIShared.ActualAtSitesMatrix

open BiranII.OriginalIntrinsicChartData
open BiranII.OriginalNativeIndividualTestsOutput
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero

theorem ten_three_upper
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (C : Data p) (o : J → Cluster k)
    (P : Labels I J → k × k) (hAll : ActualFin3AllSystems P) :
    let _ : DecidableEq J := Classical.decEq J
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := C.mark r.1 (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let Out := (originalFiniteProjectiveCenter P).blowup
    let _ : Out.Over (Spec (CommRingCat.of k)) := ⟨originalGlobalFirstGround P⟩
    ∃ hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier,
      ∀ (n : I → ℕ) (D : ℕ),
        let δ (T : Finset (Even o)) (j : J) : ℤ := if raises o ∅ T j then 1 else 0
        let Q (T : Finset (Even o)) := originalFiniteProjectiveWeightedLine p
          (Sum.elim n (fun j => (((o j).v.l : ℤ) + δ T j).toNat)) (D : ℤ)
        let ord (T : Finset (Even o)) (r : J × Fin 3) : ℤ :=
          (![ ((o r.1).v.p : ℤ),((o r.1).v.q : ℤ),((o r.1).v.r : ℤ)] : Fin 3 → ℤ) r.2 - δ T r.1
        ∃ M : Finset (Even o) → InvertibleSheaf X,
          (∀ T, ∃ hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (Q T),
            mk (M T) = LineBundleClass.pullback β (mk (⟨Q T,hQ⟩ : InvertibleSheaf Y)) *
              (∏ r, mk (hCart r).toInvertibleSheaf ^ ord T r)) ∧
          (∀ T, Module.finrank k Γ((M T).obj,⊤) = EPI.Quartet.Cluster.hZero p n o D ∅ ∅ T) ∧
          Module.finrank k Γ(originalFiniteProjectiveWeightedLine P (totalWeight n o) (D : ℤ),⊤) ≤
            Finset.univ.sup (fun T : Finset (Even o) => Module.finrank k Γ((M T).obj,⊤) -
              ∑ i ∈ Finset.univ \ T, (o i.val).v.core.b) := by
  classical
  intro dec Y π m I₂ X β overY overX Out overOut
  let _ : DecidableEq J := dec
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : Out.Over (Spec (CommRingCat.of k)) := overOut
  have base := actual_original_cluster_modified_total_line_hZero p hp o C.s C.hs C.a C.e
    C.hKeep C.hOther C.hCoe C.hRatio
  obtain ⟨_,_,_,hCart₀,_,_⟩ := base (fun _ => 0) ∅ ∅ ∅ (by simp) 0
  have hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier := hCart₀
  refine ⟨hCart,?_⟩
  intro n D δ Q ord
  have rows (T : Finset (Even o)) : ∃ M : InvertibleSheaf X,
      (∃ hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (Q T),
        mk M = LineBundleClass.pullback β (mk (⟨Q T,hQ⟩ : InvertibleSheaf Y)) *
          (∏ r, mk (hCart r).toInvertibleSheaf ^ ord T r)) ∧
      Module.finrank k Γ(M.obj,⊤) = EPI.Quartet.Cluster.hZero p n o D ∅ ∅ T := by
    have h := base n ∅ ∅ T (by simp) D
    have low (j : J) : ¬ lowers o ∅ j := by simp [lowers]
    simp only [low,ite_false] at h
    obtain ⟨_,_,hQ,_,⟨M,e,_⟩,r⟩ := h
    exact ⟨M,⟨hQ,e⟩,(r M e).2⟩
  choose M c r using rows
  refine ⟨M,c,r,?_⟩
  simp only [r]
  exact actual_native_ordinary_cluster_polynomial_bound p hp n o P hAll D

end
end BiranII.NativeEvenUpper
