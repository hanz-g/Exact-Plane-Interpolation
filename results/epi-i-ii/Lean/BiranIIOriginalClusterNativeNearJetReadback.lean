import BiranIIOriginalClusterNearStrictRows
import BiranIIOriginalMovingDirectionCanonicalStrictJetReadback

/-! Literal actual native three near fat restrictions, on the unchanged
first weighted section and original quartet. No new polynomial source
or frame is postulated; the given first canonical readback is retained. -/
namespace BiranII.OriginalClusterNativeNearJetReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Incidence.Coble.PlaneBlowup
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalProjectiveX0WeightFrame
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalWeightedRadialFactor
open BiranII.OriginalMovingDirectionCanonicalUnweightedReadback
open BiranII.NativeOriginalDirectionGlobalWeightedSection
open BiranII.NativeOriginalFirstDirectionStrictQuotient BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeGlobalAffineFrameMarkedEvaluation BiranII.NativeClosedLineDiagram
open BiranII.NativeIdealLineMultiplication BiranII.NativePullbackTopUnitNaturality
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

open EPI.Quartet EPI.Quartet.Cluster
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalMovingDirectionCanonicalStrictJetReadback

/-- The original fixed trio, chosen from exactly the original selected
pair of actual global pivots, consists of distinct closed marks. -/
theorem actual_original_cluster_native_ray_roster
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hCoe : ∀ i f, e i (coefficient (center p) (a i) s f) =
      nativeSelectedCutBaseCoeff (p j) i s f)
    (hRatio : ∀ i : Fin 2, e i (includeChart (center p) (a i) s
        (reesChartRatio (center p) (a i) (a i.rev))) =
      localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s)
        (EPI.Incidence.Coble.PlaneBlowup.slope (p j) i))
    (o : Cluster k) :
    let q (r : Fin 3) := originalSelectedNearRayMark p j s a e hKeep
      (originalClusterRayRoster o r)
    (∀ r, IsClosedImmersion (q r) ∧
      q r ≫ (originalFiniteProjectiveCenter p).blowupToBase =
        originalPointX₀ (p j).1 (p j).2) ∧
    Function.Injective (fun r : Fin 3 => q r (⊥ : PrimeSpectrum k)) := by
  intro q
  refine ⟨?_,actual_original_selected_near_ray_roster_injective p j s a e hKeep
    hRatio (originalClusterRayRoster o) (actual_original_cluster_ray_roster_nonparallel o)⟩
  intro r
  let i := originalNearPivot (originalClusterRayRoster o r)
  let t := originalNearSlope (originalClusterRayRoster o r)
  exact ⟨actual_original_global_selected_direction_mark_closed p j i s (a i) (e i)
    (hCoe i) hKeep t,actual_original_global_selected_direction_mark_over_base
      p j i s (a i) (e i) (hCoe i) hKeep t⟩

/-- The original withOrders condition on the single actual polynomial
readback is exactly vanishing of the same actual weighted section on each
of its three original marked fat near points. -/
theorem actual_original_cluster_native_near_jet_readback
    (p : ι → k × k) (j : ι) (s : R k) (hs : s ≠ 0)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b))
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ i f, e i (coefficient (center p) (a i) s f) =
      nativeSelectedCutBaseCoeff (p j) i s f) (nV : ι → ℕ) (d : ℕ)
    (o : Cluster k) (nP nQ nR : ℕ) :
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let H := originalFiniteProjectiveExceptionalWeight p nV
    let D := Proj.twistingSheaf (planeGrading k) (d : ℤ)
    let Q := (pullback β).obj D
    let L := originalFiniteProjectiveWeightedLine p nV d
    ∀ (F : planeGrading k d) (σ : Γ(L,⊤)),
      let f : R k := TauCeti.dehomogenize (R := k) (0 : Fin 3) F.val
      f ∈ markedIdeal (p j)^nV j →
      (nativeIdealLineMultiplication H Q).app ⊤ σ =
          ((pullbackPushforwardAdjunction β).unit.app D).app ⊤
            (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ F) →
      (withOrders o (p j) ⟨nV j,nP,nQ,nR⟩ f ↔
        let qA := originalSelectedNearRayMark p j s a e hKeep (o.b-o.a)
        let qB := originalSelectedNearRayMark p j s a e hKeep (o.c-o.a)
        let qD := originalSelectedNearRayMark p j s a e hKeep (originalClusterThirdRay o)
        (nativePushPullLineUnit (qA.ker^nP).subschemeι L).app ⊤ σ = 0 ∧
        (nativePushPullLineUnit (qB.ker^nQ).subschemeι L).app ⊤ σ = 0 ∧
        (nativePushPullLineUnit (qD.ker^nR).subschemeι L).app ⊤ σ = 0) := by
  intro β H D Q L F σ f hOrder hGlobal
  have hRead (v : k × k) (m : ℕ) :
      (nativePushPullLineUnit ((originalSelectedNearRayMark p j s a e hKeep v).ker^m).subschemeι L).app ⊤ σ = 0 ↔
        EPI.Incidence.Coble.PlaneBlowup.strict (p j) (originalNearPivot v) (nV j) f ∈
          markedIdeal (0,originalNearSlope v)^m :=
    actual_original_selected_direction_canonical_strict_jet_readback
      p j (originalNearPivot v) s hs hKeep hOther (a (originalNearPivot v))
      (e (originalNearPivot v)) (hCoe (originalNearPivot v)) nV d F σ hOrder hGlobal
      (originalNearSlope v) m
  have hPoly := actual_original_cluster_with_orders_strict_rays o (p j)
    ⟨nV j,nP,nQ,nR⟩ f
  constructor
  · intro h
    obtain ⟨_,ha,hb,hd⟩ := hPoly.mp h
    exact ⟨(hRead (o.b-o.a) nP).mpr ha,(hRead (o.c-o.a) nQ).mpr hb,
      (hRead (originalClusterThirdRay o) nR).mpr hd⟩
  · intro h
    exact hPoly.mpr ⟨hOrder,(hRead (o.b-o.a) nP).mp h.1,
      (hRead (o.c-o.a) nQ).mp h.2.1,(hRead (originalClusterThirdRay o) nR).mp h.2.2⟩

end
end BiranII.OriginalClusterNativeNearJetReadback
