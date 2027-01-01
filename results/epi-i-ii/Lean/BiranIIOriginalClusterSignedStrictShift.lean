import BiranIIOriginalClusterOfficialStrictTotalClass
import Mathlib.Data.Fintype.BigOperators

/-! The signed strict exceptional shifts on the literal same original
two-stage marked blowup. The three marked near terms cancel the actual
total proper exceptional pullback, not a numerical surrogate. -/
namespace BiranII.OriginalClusterSignedStrictShift
open BiranII.OriginalClusterOfficialStrictTotalGlobal
open BiranII.OriginalClusterTotalProperCartier
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalClusterNearOfficialLocalProduct
open BiranII.NativeMarkedStrictProductGluing
open EPIPaperI.OriginalLabelledPointDisjointness
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open EPIOneMarkedRees BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalClusterNativeNearJetReadback
open BiranII.OriginalMovingDirectionGlobalNearDisjointness
open BiranII.NativeOriginalClusterNearRegularPair
open BiranII.NativeOriginalClusterNearKernelPair
open BiranII.NativeClusterNearOwnPrincipalCentre
open BiranII.OriginalClusterActualNearOwnPrincipalCentre
open BiranII.OriginalClusterNearRefinedRadius
open BiranII.NativeClusterOfficialPairStrictProduct
open BiranII.FiniteIdealSheafOpenCover
open EPI.Incidence.Coble.BlowCenter (sheaf place contract square reesIso)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalClusterOfficialStrictTotalClass

theorem actual_original_cluster_signed_strict_shift
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (s : J → R k)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i)) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (.inr r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I₂ : Y.IdealSheafData := ⨅ r, (m r).ker
    let β := I₂.blowupToBase
    let D (b : I ⊕ J) := (originalPointX₀ (p b).1 (p b).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase
    let S (b : I ⊕ J) := (I₂.blowupMap (D b).subschemeι).ker
    let F (r : J × Fin 3) := (m r).ker.comap β
    ∃ (hD : ∀ b, (D b).IsEffectiveCartier)
      (hS : ∀ b, (S b).IsEffectiveCartier)
      (hF : ∀ r, (F r).IsEffectiveCartier),
      ∀ δ : J → ℤ,
        (∏ j, LineBundleClass.pullback β (mk (hD (.inr j)).toInvertibleSheaf) ^ δ j) *
          (∏ r : J × Fin 3, mk (hF r).toInvertibleSheaf ^ (-δ r.1)) =
          ∏ j, mk (hS (.inr j)).toInvertibleSheaf ^ δ j := by
  classical
  intro Y m I₂ β D S F
  obtain ⟨hD,hS,hF,hClass⟩ :=
    actual_original_cluster_official_strict_total_class p hp Sum.inr
      (fun _ _ h => Sum.inr.inj h) o s a e hKeep hCoe hRatio
  refine ⟨hD,hS,hF,?_⟩
  let d (j : J) : LineBundleClass I₂.blowup :=
    LineBundleClass.pullback β (mk (hD (.inr j)).toInvertibleSheaf)
  let g (j : J) : LineBundleClass I₂.blowup := mk (hS (.inr j)).toInvertibleSheaf
  let f (r : J × Fin 3) : LineBundleClass I₂.blowup := mk (hF r).toInvertibleSheaf
  have hC (j : J) : d j = g j * ∏ i : Fin 3, f (j,i) := by
    let _ : DecidableEq (I ⊕ J) := Classical.decEq (I ⊕ J)
    let T₀ : Finset (J × Fin 3) := Finset.univ.filter
      (fun b : J × Fin 3 => Sum.inr b.1 = (Sum.inr j : I ⊕ J))
    let T : Finset (J × Fin 3) := Finset.univ.filter (fun b => b.1 = j)
    have h : d j = g j * ∏ r ∈ T₀, f r := hClass (Sum.inr j)
    have hFilter : T₀ = T := by
      ext r
      simp only [T₀,T,Finset.mem_filter,Sum.inr.injEq]
    rw [hFilter] at h
    have hT : ∏ r ∈ T, f r = ∏ i : Fin 3, f (j,i) := by
      have hmem (r : J × Fin 3) (hr : r ∈ T) : r.1 = j :=
        (Finset.mem_filter.mp hr).2
      apply Finset.prod_bij (fun r _ => r.2)
      · intro _r _hr
        exact Finset.mem_univ _
      · intro r hr t ht he
        exact Prod.ext ((hmem r hr).trans (hmem t ht).symm) he
      · intro i _hi
        exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
      · intro r hr
        exact congrArg f (Prod.ext (hmem r hr) rfl)
    exact h.trans (congrArg (fun x => g j * x) hT)
  intro δ
  change (∏ j, d j ^ δ j) * (∏ r : J × Fin 3, f r ^ (-δ r.1)) = ∏ j, g j ^ δ j
  rw [Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _hj
  change d j ^ δ j * (∏ i : Fin 3, f (j,i) ^ (-δ j)) = g j ^ δ j
  have hInv : (∏ i : Fin 3, f (j,i) ^ (-δ j)) = (∏ i : Fin 3, f (j,i)) ^ (-δ j) :=
    Finset.prod_zpow (fun i : Fin 3 => f (j,i)) Finset.univ (-δ j)
  rw [hC j,mul_zpow,hInv,mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,mul_one]

end
end BiranII.OriginalClusterSignedStrictShift
