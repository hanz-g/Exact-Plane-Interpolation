import BiranIIOriginalClusterActualNearSecondKernel
import BiranIIOriginalClusterNativeNearKernelPlaneSystem

/-! Same actual original composite blowup and original signed near
weights. The sections of every representative of this actual line
class are linearly equivalent to the literal original planeSystem. -/
namespace BiranII.OriginalClusterSignedTwoStagePlaneSystem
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
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterActualNearSecondKernel
open BiranII.OriginalClusterNativeNearKernelPlaneSystem

theorem actual_original_cluster_signed_two_stage_planeSystem
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k) (hs : ∀ j, s j ≠ 0)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hOther : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b))
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i))
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) (D : ℕ) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let Y := (originalFiniteProjectiveCenter p).blowup
    let π := originalGlobalFirstGround p
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let X := I₂.blowup
    let β := I₂.blowupToBase
    let Q := originalFiniteProjectiveWeightedLine p n₁ D
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) ∧
    Pairwise (fun a b : J × Fin 3 => Disjoint (m a).ker.support (m b).ker.support) ∧
    ∃ (hQ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y Q)
      (hCart : ∀ r, ((m r).ker.comap β).IsEffectiveCartier),
      let C := LineBundleClass.pullback β (mk (⟨Q,hQ⟩ : InvertibleSheaf Y)) *
        (∏ r, mk (hCart r).toInvertibleSheaf ^ nH r)
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      ∀ (N : InvertibleSheaf X), mk N = C →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[k] planeSystem p n o D w) := by
  classical
  intro n₁ w Y π m I₂ X β Q ovY ovX
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  have hSecond := actual_original_cluster_signed_second_kernel p hp Sum.inr (fun _ _ h => Sum.inr.inj h)
    o s a e hKeep hCoe hRatio n₁ (D : ℤ) nH hn
  obtain ⟨hInj,hDisj,hQ,hCart,hRep,hKernel⟩ := hSecond
  have hNear := actual_original_cluster_native_near_kernel_planeSystem
    p hp o s hs a e hKeep hOther hCoe n nV nH D
  obtain ⟨P⟩ := hNear
  refine ⟨hInj,hDisj,hQ,hCart,hRep,?_⟩
  intro N hN
  obtain ⟨_,K,_⟩ := hKernel N hN
  exact ⟨K.trans P⟩

end
end BiranII.OriginalClusterSignedTwoStagePlaneSystem
