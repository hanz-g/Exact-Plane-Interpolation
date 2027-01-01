import BiranIIOriginalClusterOfficialStrictTotalGlobal
import BiranIIOriginalClusterTotalProperCartier
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! The genuine original total-versus-strict exceptional equality in
the Picard group, on the same marked twice blown projective plane.
Cartier of the total is proved for the nonflat dominant morphism;
Cartier of the strict and each original near divisor follows from
the actual ideal product, not from a formal numerical shift. -/
namespace BiranII.OriginalClusterOfficialStrictTotalClass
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
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_cluster_official_strict_total_class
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
    let D (j : ι) := (originalPointX₀ (p j).1 (p j).2).ker.comap
      (originalFiniteProjectiveCenter p).blowupToBase
    let S (j : ι) := (I.blowupMap (D j).subschemeι).ker
    let F (b : J × Fin 3) := (m b).ker.comap β
    let _ : DecidableEq ι := Classical.decEq ι
    let T (j : ι) := Finset.univ.filter (fun b : J × Fin 3 => label b.1 = j)
    ∃ (hD : ∀ j, (D j).IsEffectiveCartier)
      (hS : ∀ j, (S j).IsEffectiveCartier)
      (hF : ∀ b, (F b).IsEffectiveCartier),
      ∀ j : ι, LineBundleClass.pullback β (mk (hD j).toInvertibleSheaf) =
        mk (hS j).toInvertibleSheaf * ∏ b ∈ T j, mk (hF b).toInvertibleSheaf := by
  classical
  intro Y m I β D S F dec T
  let _ : DecidableEq ι := dec
  have hG := actual_original_cluster_total_proper_cartier p hp label hLabel o s a e
    hKeep hCoe hRatio
  have hEq (j : ι) : (D j).comap β = S j * (∏ b ∈ T j, F b) :=
    actual_original_cluster_official_strict_total_global p hp label hLabel o s a e
      hKeep hCoe hRatio j
  have hD (j : ι) : (D j).IsEffectiveCartier := (hG.2.2.2 j).1
  have hTotal (j : ι) : ((D j).comap β).IsEffectiveCartier := (hG.2.2.2 j).2
  have hC (j : ι) : (S j * (∏ b ∈ T j, F b)).IsEffectiveCartier :=
    (congrArg (fun L : I.blowup.IdealSheafData => L.IsEffectiveCartier) (hEq j)).mp (hTotal j)
  have hS (j : ι) : (S j).IsEffectiveCartier := (hC j).of_mul_left
  have hP (j : ι) : (∏ b ∈ T j, F b).IsEffectiveCartier := (hC j).of_mul_right
  have hF (b : J × Fin 3) : (F b).IsEffectiveCartier := by
    have hb : b ∈ T (label b.1) := by
      change b ∈ Finset.univ.filter (fun a : J × Fin 3 => label a.1 = label b.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,rfl⟩
    exact TauCeti.isEffectiveCartier_prod_iff.mp (hP (label b.1)) b hb
  refine ⟨hD,hS,hF,?_⟩
  intro j
  have hPClass : mk (hP j).toInvertibleSheaf =
      ∏ b ∈ T j, mk (hF b).toInvertibleSheaf :=
    (mk_toInvertibleSheaf_prod (T j) (fun b _ => hF b)).trans
      (Finset.prod_attach (T j) (fun b => mk (hF b).toInvertibleSheaf))
  calc
    LineBundleClass.pullback β (mk (hD j).toInvertibleSheaf) =
        mk (hTotal j).toInvertibleSheaf := (hD j).pullback_mk_toInvertibleSheaf (hTotal j)
    _ = mk (TauCeti.isEffectiveCartier_mul (hS j) (hP j)).toInvertibleSheaf :=
      mk_toInvertibleSheaf_congr (hTotal j) _ (hEq j)
    _ = mk (hS j).toInvertibleSheaf * mk (hP j).toInvertibleSheaf :=
      mk_toInvertibleSheaf_mul (hS j) (hP j)
    _ = _ := congrArg (fun C => mk (hS j).toInvertibleSheaf * C) hPClass

end
end BiranII.OriginalClusterOfficialStrictTotalClass
