import BiranIIOriginalFiniteTwoStageEulerGeometry
import BiranIIOriginalClusterNativeNearJetReadback
import BiranIIOriginalMovingDirectionGlobalNearDisjointness
import BiranIIOriginalMovingDirectionGlobalWeightedLine
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! Actual total transform of each original proper exceptional
divisor in the second marked blowup is Cartier. This uses the
dominant integral second morphism, not an invalid flat-pullback
assumption on the blowup. No section-rank calculation. -/
namespace BiranII.OriginalClusterTotalProperCartier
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
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_cluster_total_proper_cartier
    (p : ι → k × k) (hp : Function.Injective p)
    (label : J → ι) (hLabel : Function.Injective label)
    (o : J → Cluster k) (s : J → R k)
    (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (label j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (label j))) (s j) ≠ 0)
    (hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
      nativeSelectedCutBaseCoeff (p (label j)) i (s j) f)
    (hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (label j)) i (nativeCoeff (p (label j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (label j)) i))
    :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let m (r : J × Fin 3) := originalSelectedNearRayMark p (label r.1) (s r.1)
      (a r.1) (e r.1) (hKeep r.1) (originalClusterRayRoster (o r.1) r.2)
    let I : Y.IdealSheafData := ⨅ r, (m r).ker
    let β := I.blowupToBase
    IsIntegral Y ∧ IsIntegral I.blowup ∧ IsDominant β ∧
      (∀ j : ι,
        let D := (originalPointX₀ (p j).1 (p j).2).ker.comap (originalFiniteProjectiveCenter p).blowupToBase
        D.IsEffectiveCartier ∧ (D.comap β).IsEffectiveCartier) := by
  classical
  intro Y m I β
  let π := originalGlobalFirstGround p
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let q (j : J) (i : Fin 3) := m (j,i)
  have hR (j : J) :
      (∀ i : Fin 3, IsClosedImmersion (q j i) ∧ q j i ≫ β₁ =
        originalPointX₀ (p (label j)).1 (p (label j)).2) ∧
      Function.Injective (fun i : Fin 3 => q j i (⊥ : PrimeSpectrum k)) :=
    actual_original_cluster_native_ray_roster p (label j) (s j) (a j) (e j)
      (hKeep j) (hCoe j) (hRatio j) (o j)
  have hOver (j : J) (i : Fin 3) := ((hR j).1 i).2
  have hWithin (j : J) := (hR j).2
  have hInj : Function.Injective (fun r : J × Fin 3 => m r (⊥ : PrimeSpectrum k)) :=
    actual_original_global_near_roster_injective p hp label hLabel q hOver hWithin
  have hbase (r : J × Fin 3) : m r ≫ π = 𝟙 (Spec (CommRingCat.of k)) := by
    let πP := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
    change m r ≫ β₁ ≫ πP = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ πP) (hOver r.1 r.2)).trans
        (originalPointX₀_over_coefficients (p (label r.1)).1 (p (label r.1)).2))
  have hY := actual_original_finite_first_geometry p hp
  let _ : IsIntegral Y := hY.1
  let _ : IsProper π := hY.2.1
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have hNe : ((I.support.compl : Y.Opens) : Set Y).Nonempty :=
    actual_original_finite_second_off_nonempty p hp m hbase hInj
  have hSupp : I.support ≠ ⊤ := by
    intro h
    obtain ⟨x,hx⟩ := hNe
    have hx' : x ∉ I.support := hx
    exact hx' ((congrArg (fun U : TopologicalSpace.Closeds Y => x ∈ U) h).mpr
      (show x ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ x))
  let _ : IsIntegral I.blowup := I.isIntegral_blowup hSupp
  let _ : TauCeti.AlgebraicGeometry.IsModification β := I.isModification_blowupToBase_of_irreducibleSpace hSupp
  let _ : IsDominant β := inferInstance
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  intro j D
  let N (b : ι) : ℕ := if b = j then 1 else 0
  have hN : originalFiniteProjectiveWeight p N =
      (originalPointX₀ (p j).1 (p j).2).ker := by
    unfold originalFiniteProjectiveWeight N
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro b hb hbj
      simp [hbj]
  have hD : D.IsEffectiveCartier := by
    change (((originalPointX₀ (p j).1 (p j).2).ker).comap β₁).IsEffectiveCartier
    rw [← hN]
    exact actual_original_finite_projective_exceptional_weight_cartier p hp N
  exact ⟨hD,hD.comap_of_isDominant β⟩

end
end BiranII.OriginalClusterTotalProperCartier
